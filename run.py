#!/usr/bin/env python3
"""Compute reusability metrics for one project in a config file.

    python3 run.py CONFIG.json PROJECT [--set SET] [--jobs N]

Steps:
  1. extract every problem's direct library dependencies from the compiled
     `.olean` files (one Lean process per problem, N in parallel, cached);
  2. build the library's own dependency graph (one Lean process);
  3. compute the metrics and print a summary.

Results: <out>/<PROJECT>_reusability_metrics_<SET>.json (default out: ./out).
Re-running reuses the cache; pass --refresh after rebuilding the Lean project.
"""
from __future__ import annotations

import argparse
import json
import os
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path

SRC = Path(__file__).resolve().parent / "src"


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("config", type=Path, help="config JSON (see make_config.py)")
    ap.add_argument("project", help="project key in the config")
    ap.add_argument("--set", dest="setname", default="test", help="problem set to score (default: test)")
    ap.add_argument("--jobs", type=int, default=8, help="parallel Lean processes (default: 8)")
    ap.add_argument("--out", type=Path, default=Path("out"), help="output + cache directory (default: ./out)")
    ap.add_argument("--refresh", action="store_true", help="discard this project's cached Lean output")
    ap.add_argument("--lean-timeout", type=int, default=1800, help="seconds per Lean process (default: 1800)")
    ap.add_argument("--max-paths", default="1000000",
                    help="Hourglass path-enumeration limit (default: 1000000); above it Hourglass is undefined")
    ap.add_argument("--tau", default="9/10", help="Hourglass coverage threshold (default: 9/10)")
    ap.add_argument("--edges", choices=("all", "value", "type"), default="all",
                    help="library-internal edges to follow (default: all = type + value)")
    a = ap.parse_args()

    config, out = a.config.resolve(), a.out.resolve()
    os.environ.update(REUSE_CONFIG=str(config), REUSE_OUT=str(out),
                      REUSE_LEAN_TIMEOUT=str(a.lean_timeout))
    sys.path.insert(0, str(SRC))
    import measure  # noqa: E402  (reads the environment above at import)

    specs = json.loads(config.read_text())
    if a.project not in specs:
        sys.exit(f"unknown project {a.project!r}; config has: {', '.join(specs)}")
    spec = specs[a.project]
    if a.setname not in spec.get("sets", {}):
        sys.exit(f"project {a.project!r} has no set {a.setname!r}; sets: {', '.join(spec.get('sets', {}))}")

    cache_dir = out / "cache"
    cache_dir.mkdir(parents=True, exist_ok=True)
    if a.refresh:
        for f in cache_dir.glob(f"{a.project}_*.json"):
            f.unlink()

    # ---- 1. per-problem edges, in parallel ---------------------------------
    # measure.py measures every set of the project, so every set is prefilled.
    # Same calls and cache paths measure.py itself would use.
    root = measure.project_root(spec)
    ns, libdir = spec.get("ns", spec["libdir"]), spec["libdir"]
    pool = measure.pool_oleans(root, libdir, spec.get("source_backed_pool", True),
                               measure.lib_root(root, spec))
    if not pool:
        sys.exit(f"no compiled library found under {measure.build_dir(measure.lib_root(root, spec)) / libdir}; "
                 f"run `lake build` in {root}")
    jobs, links, unbuilt = {}, [], []
    for setname, entries in spec["sets"].items():
        for pid, patterns in entries.items():
            cache = cache_dir / f"{a.project}_{setname}_{pid}.json"
            if not measure.expand(root, patterns, ".olean"):
                unbuilt.append(f"{setname}/{pid}")
            elif tuple(patterns) in jobs:
                links.append((jobs[tuple(patterns)], cache))
            else:
                jobs[tuple(patterns)] = cache
    if unbuilt:
        sys.exit(f"{len(unbuilt)} problem(s) have no compiled .olean (not built, or failed to build), "
                 f"e.g. {unbuilt[:5]}. Build them (`lake build <Module>`) or remove them from the config.")

    todo = [(k, c) for k, c in jobs.items() if not c.is_file()]
    print(f"[1/3] {a.project}: library {len(pool)} modules; {len(jobs)} problems, "
          f"{len(todo)} to extract ({a.jobs} parallel)", flush=True)
    failed = []

    def extract(patterns, cache):
        measure.run_edges(root, ns, measure.expand(root, list(patterns), ".olean"), pool, cache,
                          keep_pool=False)

    with ThreadPoolExecutor(a.jobs) as ex:
        futures = {ex.submit(extract, k, c): c for k, c in todo}
        for i, f in enumerate(as_completed(futures), 1):
            try:
                f.result()
            except Exception as e:  # report all failures at the end
                failed.append(f"{futures[f].name}: {str(e)[-300:]}")
            if i % 50 == 0 or i == len(futures):
                print(f"      {i}/{len(futures)} done, {len(failed)} failed", flush=True)
    if failed:
        sys.exit("extraction failed:\n  " + "\n  ".join(failed))
    for src, dst in links:          # identical problem in several sets: same output
        if not dst.exists():
            os.link(src, dst)

    # ---- 2 + 3. library graph and metrics ----------------------------------
    print("[2/3] library graph + inventory", flush=True)
    cmd = [sys.executable, str(SRC / "reusability_metrics.py"), a.project, "--set", a.setname,
           "--prepare-inputs", "--output-dir", str(out), "--max-paths", a.max_paths,
           "--tau", a.tau, "--edges", a.edges]
    r = subprocess.run(cmd, cwd=SRC, capture_output=True, text=True)
    if r.returncode != 0:
        sys.exit(f"metric computation failed:\n{(r.stdout + r.stderr)[-3000:]}")

    result = json.loads((out / f"{a.project}_reusability_metrics_{a.setname}.json").read_text())
    s, i = result["scores"], result["inputs"]
    hg = result["metricDetails"]["Hourglass"] or {}
    print(f"[3/3] {a.project}, set {a.setname}\n")
    rows = [
        ("problems |T|", f"{i['testProblems']:,}"),
        ("library declarations |L|", f"{i['libraryDeclarations']:,}"),
        ("TRD", f"{s['TRD']:.4f}"),
        ("DRE", f"{s['DRE']:.3f}" if s["DRE"] is not None else "undefined"),
        ("direct unique deps uD", f"{s['uD']:.1f}%"),
        ("transitive unique deps uT", f"{s['uT']:.1f}%"),
        ("Hourglass", f"{s['Hourglass']:.3f}" if s["Hourglass"] is not None
         else f"undefined ({i['testToLeafPaths']:,} paths > --max-paths)" if "--max-paths" in hg.get("error", "")
         else f"undefined ({hg.get('error', 'no test-to-leaf path')})"),
    ]
    w = max(len(k) for k, _ in rows)
    for k, v in rows:
        print(f"  {k:<{w}}  {v}")
    print(f"\n  full result: {out / f'{a.project}_reusability_metrics_{a.setname}.json'}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
