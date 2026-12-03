#!/usr/bin/env python3
"""The library's INTERNAL dependency graph, joined to the core/intermediate tiers.

`measure.py` answers "what does a problem reach into the library for".  It never
looks at how the library is wired to itself, so it cannot say *why* an
intermediate declaration turned out to be reusable.  This does.

One extra Lean pass: `edges.lean` with the library's own oleans as the CONSUMER
set (and the same oleans as the pool), which yields depth-1
`(library decl, library decl)` edges split into type-edges and value-edges.

  type edge   L -> D   D appears in L's STATEMENT  ("L is about D")
  value edge  L -> H   H appears in L's PROOF      ("L leans on H")

From that:
  * `deps` / `dependents` inside the library, and library fan-in
  * `coreDistance`  — BFS hops from the nearest core-API declaration along
                      value+type edges (0 = is core, 1 = a core decl uses it
                      directly, inf = no core declaration reaches it at all)
  * `subjects`      — the library DEFINITIONS in a declaration's type: the
                      vocabulary its statement is phrased in
  * `coreSubject`   — whether any of those subjects is itself core API

Written next to the measure output as `out/<project>_internal.json`.

    python3 internal.py my_project --refresh
"""
from __future__ import annotations

import argparse
import json
import sys
from collections import deque
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from names import fold, in_ns, is_statement, set_authored, set_library, user_name  # noqa: E402
from measure import (CONFIG, OUT, authored_library_names, build_dir,  # noqa: E402
                     lib_root, pool_oleans, project_root, run_edges)


def internal_edges(data: dict, ns: str) -> tuple[dict, dict, dict]:
    """-> (type_deps, value_deps, occurrences), all keyed by folded library name.

    Self-edges are dropped: an auxiliary folding onto its parent (`foo._proof_1`
    -> `foo`) would otherwise make every declaration with a proof term depend on
    itself.
    """
    tdeps: dict[str, set] = {}
    vdeps: dict[str, set] = {}
    occ: dict[tuple, int] = {}
    for cons_raw, tgt_raw, k, from_ty, from_val in data["edges"]:
        c, t = fold(user_name(cons_raw)), fold(user_name(tgt_raw))
        if not (in_ns(c, ns) and in_ns(t, ns)) or c == t:
            continue
        if from_ty:
            tdeps.setdefault(c, set()).add(t)
        if from_val:
            vdeps.setdefault(c, set()).add(t)
        occ[(c, t)] = occ.get((c, t), 0) + k
    return tdeps, vdeps, occ


def bfs_distance(seeds: set, succ: dict, universe: set) -> dict:
    """Hops from the seed set along `succ` (seed -> dependency)."""
    dist = {s: 0 for s in seeds if s in universe}
    q = deque(dist)
    while q:
        n = q.popleft()
        for m in succ.get(n, ()):
            if m in universe and m not in dist:
                dist[m] = dist[n] + 1
                q.append(m)
    return dist


def build(project: str, refresh: bool) -> dict:
    spec = json.loads(CONFIG.read_text())[project]
    root = project_root(spec)
    ns, libdir = spec["ns"], spec["libdir"]
    pool = pool_oleans(root, libdir, spec.get("source_backed_pool", True),
                       lib_root(root, spec))
    if not pool:
        raise SystemExit(f"{project}: no library oleans")

    cache = OUT / "cache" / f"{project}_internal_edges.json"
    if refresh and cache.is_file():
        cache.unlink()
    data = run_edges(root, ns, pool, pool, cache)
    # Same membership and folding policy as measure.py (see names.py).
    set_authored(authored_library_names(root, pool, data["pool"]))
    set_library({user_name(r["user"]) for r in data["pool"]})

    m = json.loads((OUT / f"{project}.json").read_text())
    inv = m["inventory"]                       # decl -> kind
    core = set(m["coreByKind"]["all"])
    universe = set(inv)

    tdeps, vdeps, occ = internal_edges(data, ns)
    alldeps = {n: (tdeps.get(n, set()) | vdeps.get(n, set())) for n in universe}

    dependents: dict[str, set] = {n: set() for n in universe}
    tdependents: dict[str, set] = {n: set() for n in universe}
    vdependents: dict[str, set] = {n: set() for n in universe}
    for n in universe:
        for d in alldeps.get(n, ()):
            if d in dependents:
                dependents[d].add(n)
        for d in tdeps.get(n, ()):
            if d in tdependents:
                tdependents[d].add(n)
        for d in vdeps.get(n, ()):
            if d in vdependents:
                vdependents[d].add(n)

    dist_all = bfs_distance(core, alldeps, universe)
    dist_val = bfs_distance(core, {n: vdeps.get(n, set()) for n in universe}, universe)

    defs = {n for n, k in inv.items() if not is_statement(k)}
    core_defs = core & defs

    # module of each declaration, so "same file as a core decl" is answerable
    module_of = {}
    for r in data["pool"]:
        f = fold(user_name(r["user"]))
        if in_ns(f, ns):
            module_of.setdefault(f, Path(r["olean"]).with_suffix("").name)
    # a fold target may only appear via its auxiliaries; fill the rest in
    for r in data["pool"]:
        f = fold(user_name(r["user"]))
        module_of.setdefault(f, Path(r["olean"]).with_suffix("").name)

    rows = {}
    for n in sorted(universe):
        subj = sorted(tdeps.get(n, set()) & defs)
        rows[n] = {
            "kind": inv[n],
            "tier": "core" if n in core else "intermediate",
            "module": module_of.get(n, "?"),
            "typeDeps": sorted(tdeps.get(n, set())),
            "valueDeps": sorted(vdeps.get(n, set())),
            "deps": sorted(alldeps.get(n, set())),
            "dependents": sorted(dependents[n]),
            "coreDependents": sorted(dependents[n] & core),
            "valueCoreDependents": sorted(vdependents[n] & core),
            "typeCoreDependents": sorted(tdependents[n] & core),
            "fanIn": len(dependents[n]),
            "fanOut": len(alldeps.get(n, set())),
            "coreDistance": dist_all.get(n, -1),        # -1 = unreachable
            "coreValueDistance": dist_val.get(n, -1),
            "subjects": subj,
            "coreSubjects": sorted(set(subj) & core_defs),
        }

    return {
        "project": project,
        "namespace": ns,
        "libraryModules": len(pool),
        "declarations": len(universe),
        "core": sorted(core),
        "coreDefs": sorted(core_defs),
        "defs": sorted(defs),
        "rows": rows,
    }


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("projects", nargs="*")
    ap.add_argument("--refresh", action="store_true")
    a = ap.parse_args()
    names = a.projects or list(json.loads(CONFIG.read_text()))
    for p in names:
        if not (OUT / f"{p}.json").is_file():
            print(f"skip {p}: run measure.py first", file=sys.stderr)
            continue
        d = build(p, a.refresh)
        (OUT / f"{p}_internal.json").write_text(json.dumps(d, indent=1))
        n_reach = sum(1 for r in d["rows"].values() if r["coreDistance"] >= 0)
        print(f"{p}: {d['declarations']} decls, "
              f"{sum(len(r['deps']) for r in d['rows'].values())} internal edges, "
              f"{n_reach} reachable from core")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
