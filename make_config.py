#!/usr/bin/env python3
"""Write (or extend) a config file for run.py: one problem per matching file.

    python3 make_config.py --config config.json --name myproj \
        --root /path/to/lean/project --library MyLib \
        --problems 'Problems/**/*.lean' [--set test]

* --root      the Lean project (the folder with lakefile.lean / lakefile.toml)
* --library   the library's top folder under --root (its modules = the library L)
* --problems  glob(s) relative to --root; each matching file is one problem.
              Repeat the flag for several globs.
* --attach    optional pattern(s) of extra modules that belong to a problem,
              with {stem} = the problem file's name without .lean, e.g.
              'Problems/Specifications/{stem}' (attached only if the file exists).
* --set       name of the problem set (default: test); run again with another
              --set to add a second set to the same project.

Problem ids are the file paths relative to --root, without `.lean`. Edit the
JSON by hand for anything else (e.g. several files per problem, see README).
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--config", type=Path, required=True)
    ap.add_argument("--name", required=True, help="project key")
    ap.add_argument("--root", type=Path, required=True)
    ap.add_argument("--library", required=True, help="library folder under --root, e.g. MyLib")
    ap.add_argument("--problems", action="append", required=True, help="glob relative to --root")
    ap.add_argument("--attach", action="append", default=[], help="extra module pattern with {stem}")
    ap.add_argument("--set", dest="setname", default="test")
    a = ap.parse_args()

    root = a.root.resolve()
    if not (root / a.library).is_dir():
        raise SystemExit(f"library folder not found: {root / a.library}")
    files = sorted({f for g in a.problems for f in root.glob(g) if f.suffix == ".lean"})
    lib = (root / a.library).resolve()
    files = [f for f in files if lib not in f.resolve().parents]   # never a library module
    if not files:
        raise SystemExit(f"no .lean files match {a.problems} under {root}")

    problems = {}
    for f in files:
        module = f.relative_to(root).with_suffix("").as_posix()
        patterns = [module]
        for pat in a.attach:
            extra = pat.format(stem=f.stem)
            if (root / f"{extra}.lean").is_file():
                patterns.append(extra)
        problems[module] = patterns

    config = json.loads(a.config.read_text()) if a.config.is_file() else {}
    project = config.setdefault(a.name, {"root": str(root), "libdir": a.library, "sets": {}})
    # `ns` is only a label: library membership is decided by module, not namespace.
    project.update(root=str(root), libdir=a.library, ns=a.library.replace("/", "."))
    project["sets"][a.setname] = problems
    a.config.write_text(json.dumps(config, indent=1) + "\n")
    print(f"{a.config}: project {a.name!r}, set {a.setname!r}: {len(problems)} problems, "
          f"library {a.library}/")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
