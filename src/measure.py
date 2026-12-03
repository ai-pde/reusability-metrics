#!/usr/bin/env python3
"""Core-API vs intermediate library reuse.

Two questions, one pass:

  1. Which library declarations are the library's **core API**?  A declaration
     is core API when a *training* problem uses it **explicitly** — the name is
     written in the problem's source.  Everything else the library contains is
     an **intermediate** declaration: real content, but not part of the surface
     the training problems taught anyone to call.

  2. When a *test* problem reuses the library, is it reaching for the core API
     or into the intermediate layer?  And how much of its reuse is explicit
     naming versus lemmas that `simp` and friends pulled in?

Two independent measurements are joined:

  term reuse    from the compiled `.olean`s — every library constant a problem's
                own elaborated types and proof terms mention.  This is the
                *full* reuse figure, and it includes whatever `simp`, `fun_prop`,
                `norm_num`, `positivity` and instance resolution inserted.
                Depth 1 only: never transitive.  If the problem uses `b` and `b`
                uses `c`, only `(problem, b)` is counted.

  explicit use  from the `.ilean`s — every library constant that an identifier
                *written in the source* elaborated to.  Resolves `open`ed bare
                names and dot-notation; never matches a comment.

    explicit  = in the term AND named in the source
    simp-like = in the term, NOT named in the source

Usage:
    python3 measure.py                     # every project in the config
    python3 measure.py my_project
"""
from __future__ import annotations

import argparse
import os
import re
import json
import signal
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from names import (fold, in_ns, is_statement, legacy_fold, set_extra_fold,  # noqa: E402
                   set_authored, set_library, user_name)
from ilean_refs import authored_declarations, named_edges  # noqa: E402

HERE = Path(__file__).resolve().parent
TOOL = HERE / "edges.lean"
# Set by run.py; defaults let the scripts also run standalone from src/.
CONFIG = Path(os.environ.get("REUSE_CONFIG", HERE / "projects.json")).resolve()
OUT = Path(os.environ.get("REUSE_OUT", HERE / "out")).resolve()
LEAN_TIMEOUT = int(os.environ.get("REUSE_LEAN_TIMEOUT", "1800"))   # seconds per Lean run


def project_root(spec: dict) -> Path:
    """`root` in the config is absolute or relative to the config file."""
    return (CONFIG.parent / spec["root"]).resolve()


# --------------------------------------------------------------------------
# locating build artefacts
# --------------------------------------------------------------------------
def build_dir(root: Path) -> Path:
    return root / ".lake" / "build" / "lib" / "lean"


def expand(root: Path, patterns: list[str], ext: str) -> list[Path]:
    """Module patterns (`Problems/P1`, `Helpers/P1/**`) -> artefact paths."""
    bd, found = build_dir(root), []
    for pat in patterns:
        if pat.endswith("/**"):
            base = bd / pat[:-3]
            if base.is_dir():
                found += sorted(base.rglob(f"*{ext}"))
        else:
            p = bd / f"{pat}{ext}"
            if p.is_file():
                found.append(p)
    return found


def lib_root(root: Path, spec: dict) -> Path:
    """Where the LIBRARY lives, which is not always the project itself.

    An arm may be measured against a library it did not write: the
    library may be a lake dependency, so its oleans and sources sit under
    `.lake/packages/<Dep>/`, not under
    the project's own build tree.  `libroot` (relative to the project root)
    redirects both lookups; absent, the library is the project's own, which is
    the case for every arm that built one.
    """
    lr = spec.get("libroot")
    return (root / lr).resolve() if lr else root


def pool_oleans(root: Path, libdir: str, source_backed: bool,
                libroot: Path | None = None) -> list[Path]:
    """The library's oleans.

    With `source_backed`, an olean with no matching `.lean` under the source
    tree is dropped.  A Lean build tree keeps the oleans of deleted modules, and
    counting them inflates the library denominator with content that no longer
    exists (a deleted or renamed module would otherwise still be counted).

    `libroot` defaults to `root`; pass a dependency package's directory to
    measure against a library the arm did not author.
    """
    lroot = libroot or root
    bd = build_dir(lroot) / libdir
    if not bd.is_dir():
        return []
    out = []
    for o in sorted(bd.rglob("*.olean")):
        if source_backed:
            src = lroot / o.relative_to(build_dir(lroot)).with_suffix(".lean")
            if not src.is_file():
                continue
        out.append(o)
    return out


def imports_library(root: Path, patterns: list[str], libdir: str) -> bool | None:
    """Does the problem's *source* even import the library?

    A zero-reuse row means two very different things depending on the answer.
    A problem that imports Mathlib and nothing else has a zero that is
    structural — the library was never on the table — not a choice the prover
    made.  Reporting the two cases the same way is misleading.
    """
    srcs = []
    for pat in patterns:
        if pat.endswith("/**"):
            base = root / pat[:-3]
            if base.is_dir():
                srcs += sorted(base.rglob("*.lean"))
        else:
            f = root / f"{pat}.lean"
            if f.is_file():
                srcs.append(f)
    if not srcs:
        return None
    for f in srcs:
        # Lean allows block comments before the imports, and several of these
        # files open with one.  Strip comments first; a line-by-line scan that
        # stops at the first non-import line reports a false negative on them.
        text = _strip_comments(f.read_text(errors="ignore"))
        for m in re.finditer(r"^[ \t]*import[ \t]+(\S+)", text, re.M):
            mod = m.group(1)
            if mod == libdir or mod.startswith(libdir + "."):
                return True
    return False


def _strip_comments(text: str) -> str:
    """Remove Lean block comments (nesting-aware) and line comments."""
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth += 1; i += 2; continue
        if text.startswith("-/", i) and depth:
            depth -= 1; i += 2; continue
        if depth == 0 and text.startswith("--", i):
            j = text.find("\n", i)
            i = len(text) if j < 0 else j
            continue
        if depth == 0:
            out.append(text[i])
        elif text[i] == "\n":
            out.append("\n")
        i += 1
    return "".join(out)


def module_name(root: Path, artefact: Path) -> str:
    rel = artefact.relative_to(build_dir(root)).with_suffix("")
    return ".".join(rel.parts)


# --------------------------------------------------------------------------
# the Lean pass
# --------------------------------------------------------------------------
def run_edges(root: Path, ns: str, modules: list[Path], pool: list[Path],
              cache: Path | None, keep_pool: bool = True) -> dict:
    """One `edges.lean` run, cached as JSON.

    `keep_pool=False` drops the library inventory from the cached copy: a
    per-problem run only needs its own edges, and the inventory (every library
    constant) would otherwise make each cache file as large as the library.
    """
    if cache and cache.is_file():
        return json.loads(cache.read_text())
    cmd = ["lake", "env", "lean", "--run", str(TOOL), "--module-membership",
           "--ns", ns,
           "--modules", *map(str, modules), "--pool", *map(str, pool)]
    # New session, so a timeout can kill `lake` AND its `lean` child together
    # (killing only `lake` leaves `lean` running in the background).
    p = subprocess.Popen(cmd, cwd=root, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                         text=True, start_new_session=True)
    try:
        stdout, stderr = p.communicate(timeout=LEAN_TIMEOUT)
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, signal.SIGKILL)
        p.communicate()
        raise RuntimeError(f"edges.lean timed out after {LEAN_TIMEOUT}s on {len(modules)} "
                           f"module(s), first {modules[:1]}; raise REUSE_LEAN_TIMEOUT")
    if p.returncode != 0:
        raise RuntimeError(f"edges.lean failed for {modules}:\n{stderr[-2000:]}")
    d = json.loads(stdout.strip().splitlines()[-1])
    if not keep_pool:
        d["pool"] = []
    if cache:
        cache.parent.mkdir(parents=True, exist_ok=True)
        cache.write_text(json.dumps(d))
    return d


# --------------------------------------------------------------------------
# folding raw Lean output into the authored-declaration view
# --------------------------------------------------------------------------
def inventory(pool_rows: list[dict], ns: str) -> dict[str, dict]:
    """folded library declaration -> {kind, aliases}.

    The kind is read from the *parent* constant (the one whose user-name folds
    to itself); an auxiliary must never overwrite its parent's kind.
    """
    inv: dict[str, dict] = {}
    for r in pool_rows:
        un = user_name(r["user"])
        f = fold(un)
        if not in_ns(f, ns):
            continue
        e = inv.setdefault(f, {"kind": None, "aliases": 0, "olean": r["olean"]})
        e["aliases"] += 1
        if f == un:                       # this row IS the authored declaration
            e["kind"] = r["kind"]
            e["olean"] = r["olean"]
    for e in inv.values():
        if e["kind"] is None:
            e["kind"] = "unknown"
    return inv


def term_edges(data: dict, ns: str) -> tuple[set, dict]:
    """Folded (consumer, library declaration) pairs from the compiled terms."""
    edges, occ = set(), {}
    for cons_raw, tgt_raw, k, _ty, _val in data["edges"]:
        cons, tgt = fold(cons_raw), fold(tgt_raw)
        if in_ns(cons, ns):
            continue                      # library code inside the consumer set
        if not in_ns(tgt, ns):
            continue
        if cons == tgt:
            continue
        edges.add((cons, tgt))
        occ[(cons, tgt)] = occ.get((cons, tgt), 0) + k
    return edges, occ


def inv_kind(pool_rows: list[dict], name: str) -> str:
    for r in pool_rows:
        if user_name(r["user"]) == name:
            return r["kind"]
    return "?"


def library_authored(root: Path, pool: list[Path]) -> set:
    """Declarations the library SOURCE declares, from its `.ilean` maps."""
    out = set()
    for o in pool:
        il = o.with_suffix(".ilean")
        if il.is_file():
            out |= set(authored_declarations([il]))
    return out


def authored_library_names(root: Path, pool: list[Path], pool_rows: list[dict]) -> set:
    """Library names the SOURCE authors as a theorem/def/opaque/
    axiom (ctor/rec/inductive excluded, so `S.mk` still folds onto `S`)."""
    kinds = {user_name(r["user"]): r["kind"] for r in pool_rows}
    # `.ilean` also lists generated notation/macro auxiliaries (`_aux_..._macroRules_...`);
    # a `_`-prefixed component is machine-generated by Lean convention, so those stay folded.
    return {n for n in library_authored(root, pool)
            if kinds.get(n) in ("theorem", "def", "opaque", "axiom")
            and not any(c.startswith("_") for c in n.split("."))}


def structure_fields(inv: dict, authored: set) -> dict:
    """field projection -> its structure.

    A projection is a constant in a structure's own namespace that the source
    never declares and that is not an auxiliary (it folds to itself). This is
    exactly how `Point.x` differs from `Point.IsOrigin`, which IS declared
    in the source and merely lives in the same namespace.
    """
    structs = {n for n, e in inv.items() if e["kind"] == "inductive"}
    out = {}
    for n in inv:
        for s in structs:
            if n.startswith(s + ".") and n not in authored and fold(n) == n:
                out[n] = s
    return out


def measure_problem(root: Path, ns: str, pid: str, patterns: list[str],
                    pool: list[Path], cache_key: str, libdir: str) -> dict | None:
    oleans = expand(root, patterns, ".olean")
    if not oleans:
        return None
    ileans = expand(root, patterns, ".ilean")
    data = run_edges(root, ns, oleans, pool, OUT / "cache" / f"{cache_key}.json",
                     keep_pool=False)

    authored = authored_declarations(ileans)
    consumers = {fold(user_name(r["name"])) for r in data["consumers"]}
    t_edges, t_occ = term_edges(data, ns)
    n_edges, n_occ = named_edges(ileans, ns)

    # An explicit edge is one the source names AND the compiled term keeps.
    explicit = t_edges & n_edges
    simplike = t_edges - n_edges
    # Named but absent from the term: `simp [foo]` where `foo` did not fire,
    # a `rw` the elaborator discharged another way, a name used only in a
    # docstring-free comment-free position that got specialised away.
    named_unused = n_edges - t_edges

    return {
        "id": pid,
        "modules": [module_name(root, o) for o in oleans],
        "importsLibrary": imports_library(root, patterns, libdir),
        # three different, easily-confused sizes of "the problem itself"
        "ownDeclarations": len(authored),          # what the source declares
        "ownConsumers": len(consumers),            # + structure projections; edge sources
        "ownConstants": data["declsScanned"],      # + elaboration auxiliaries; raw olean
        "ownProjections": len(consumers - authored),
        "termEdges": sorted(t_edges),
        "explicitEdges": sorted(explicit),
        "simpEdges": sorted(simplike),
        "namedUnusedEdges": sorted(named_unused),
        "edgeOccurrences": {f"{c}||{t}": t_occ[(c, t)] for c, t in sorted(t_edges)},
        "namedOccurrences": {f"{c}||{t}": n_occ[(c, t)] for c, t in sorted(n_edges)},
    }


def decls_of(edges) -> set:
    return {t for _, t in edges}


# --------------------------------------------------------------------------
# the analysis
# --------------------------------------------------------------------------
def analyse(name: str, spec: dict) -> dict:
    root = project_root(spec)
    ns, libdir = spec["ns"], spec["libdir"]
    lroot = lib_root(root, spec)
    pool = pool_oleans(root, libdir, spec.get("source_backed_pool", True), lroot)
    if not pool:
        raise SystemExit(f"{name}: no library oleans under {build_dir(lroot) / libdir}")

    # inventory: one Lean run with an empty consumer set
    inv_data = run_edges(root, ns, [], pool, OUT / "cache" / f"{name}_inventory.json")
    # Source-authored theorem/def/opaque/axiom names are never folded (names.set_authored).
    set_authored(authored_library_names(root, pool, inv_data["pool"]))
    # Library membership = constants compiled from the pool modules (names.set_library).
    set_library({user_name(r["user"]) for r in inv_data["pool"]})
    inv = inventory(inv_data["pool"], ns)

    problems: dict[str, dict[str, dict]] = {}
    for setname, entries in spec["sets"].items():
        problems[setname] = {}
        for pid, patterns in entries.items():
            m = measure_problem(root, ns, pid, patterns, pool,
                                f"{name}_{setname}_{pid}", libdir)
            if m:
                problems[setname][pid] = m

    # Optional provenance proxy: library declarations whose BASE NAME also occurs
    # among the authored declarations of some other module set.  Used where the
    # library was consolidated out of the training work rather than consumed by
    # it, so "named by a training problem" is empty by construction.
    prov_sets = spec.get("provenanceSets") or []
    prov_names = set()
    for sn in prov_sets:
        for pid, pats in spec["sets"].get(sn, {}).items():
            prov_names |= {x.split(".")[-1]
                           for x in authored_declarations(expand(root, pats, ".ilean"))}

    train = problems.get("train", {})
    # ---- core API: explicitly named by a training problem --------------------
    core_named = set()          # named in a training source
    core_term = set()           # named AND in that training term  (the strict set)
    train_term = set()          # everything training touches, simp included
    train_simp_only = set()
    for m in train.values():
        core_named |= decls_of(m["explicitEdges"]) | decls_of(m["namedUnusedEdges"])
        core_term |= decls_of(m["explicitEdges"])
        train_term |= decls_of(m["termEdges"])
    train_simp_only = train_term - core_term

    # Two defensible definitions of "core API", both computed, both reported.
    #   touched  (default) — the training problem USED it: the name is written in
    #            its source, or its compiled proof term reaches the declaration
    #            without naming it (tactic-inserted).
    #   explicit          — the name is written in the source, nothing else.
    # `touched` is the default because a declaration a training proof depends on
    # is part of what the training exercised, whether or not a human typed it.
    # Set `coreDefinition: "explicit"` in projects.json for the narrow rule.
    core_touched = core_named | train_term
    core = core_named if spec.get("coreDefinition") == "explicit" else core_touched
    intermediate = set(inv) - core
    intermediate_touched = train_term - core
    intermediate_cold = intermediate - intermediate_touched

    def bykind(names):
        st = [n for n in names if is_statement(inv.get(n, {}).get("kind", "?"))]
        return {"all": sorted(names), "statements": sorted(st),
                "definitions": sorted(set(names) - set(st))}

    result = {
        "project": name,
        "priorReport": spec.get("priorReport"),
        "armPairs": spec.get("armPairs"),
        "namespace": ns,
        "libdir": libdir,
        "libraryModules": len(pool),
        "library": {
            "declarations": len(inv),
            "statements": sum(1 for e in inv.values() if is_statement(e["kind"])),
            "definitions": sum(1 for e in inv.values() if not is_statement(e["kind"])),
        },
        "coreDefinition": spec.get("coreDefinition", "touched"),
        "coreByKind": bykind(core),
        "intermediateByKind": bykind(intermediate),
        "core": {
            "named": sorted(core_named),
            "namedAndInTerm": sorted(core_term),
            "namedNotInTerm": sorted(core_named - core_term),
            "trainTermTouched": sorted(train_term),
            "trainSimpOnly": sorted(train_simp_only),
        },
        "coreAlternative": {
            "explicit": {"count": len(core_named), "decls": sorted(core_named)},
            "touched": {"count": len(core_touched), "decls": sorted(core_touched)},
            "addedByWidening": sorted(core_touched - core_named),
        },
        "intermediate": {
            "count": len(intermediate),
            "touchedByTrainingViaSimpOnly": sorted(intermediate_touched),
            "neverTouchedInTraining": len(intermediate_cold),
        },
        "inventory": {k: v["kind"] for k, v in sorted(inv.items())},
        "sets": {},
    }

    authored = library_authored(root, pool)
    fields = structure_fields(inv, authored)
    result["structureFields"] = fields
    result["provenance"] = ({"sets": prov_sets,
                             "baseNames": sorted(prov_names),
                             "libraryMatches": sorted(
                                 x for x in inv if x.split(".")[-1] in prov_names)}
                            if prov_names else None)

    # ---- how the denominator is built, so the report can show it ------------
    legacy = {legacy_fold(user_name(r["user"])) for r in inv_data["pool"]
              if in_ns(legacy_fold(user_name(r["user"])), ns)}
    all_pool = pool_oleans(root, libdir, False, lroot)
    all_inv = inventory(run_edges(root, ns, [], all_pool,
                                  OUT / "cache" / f"{name}_inventory_all.json")["pool"], ns) \
        if len(all_pool) != len(pool) else inv
    structs = {}
    for f, st in fields.items():
        e = structs.setdefault(st, {"fields": 0, "fieldStatements": 0, "companions": 0})
        e["fields"] += 1
        e["fieldStatements"] += is_statement(inv[f]["kind"])
    for x in legacy - set(inv):
        for st in structs:
            if x.startswith(st + "."):
                structs[st]["companions"] += 1
    result["denominator"] = {
        "authored": len(authored),
        "structureProjections": len(fields),
        "total": len(inv),
        "legacyFoldTotal": len(legacy),
        "legacyFoldExtra": sorted(legacy - set(inv)),
        "legacyFoldExtraStatements": sum(
            1 for x in legacy - set(inv)
            if inv_kind(inv_data["pool"], x) in ("theorem", "axiom")),
        "allOleanModules": len(all_pool),
        "allOleanTotal": len(all_inv),
        "allOleanLegacyTotal": len({
            legacy_fold(user_name(r["user"]))
            for r in (inv_data["pool"] if len(all_pool) == len(pool) else
                      json.loads((OUT / "cache" / f"{name}_inventory_all.json").read_text())["pool"])
            if in_ns(legacy_fold(user_name(r["user"])), ns)}),
        "structures": structs,
    }

    for setname, entries in problems.items():
        result["sets"][setname] = {}
        for pid, m in entries.items():
            result["sets"][setname][pid] = classify(m, core, inv, train_term)
        # union over the set
        if entries:
            union = {
                "id": "UNION",
                "modules": [],
                "importsLibrary": any(e.get("importsLibrary") for e in entries.values()),
                **{k: sum(m[k] for m in entries.values()) for k in
                   ("ownDeclarations", "ownConsumers", "ownConstants", "ownProjections")},
                "termEdges": sorted(set().union(*(set(map(tuple, m["termEdges"])) for m in entries.values()))),
                "explicitEdges": sorted(set().union(*(set(map(tuple, m["explicitEdges"])) for m in entries.values()))),
                "simpEdges": sorted(set().union(*(set(map(tuple, m["simpEdges"])) for m in entries.values()))),
                "namedUnusedEdges": sorted(set().union(*(set(map(tuple, m["namedUnusedEdges"])) for m in entries.values()))),
                "edgeOccurrences": {},
                "namedOccurrences": {},
            }
            for m in entries.values():
                for k, v in m["edgeOccurrences"].items():
                    union["edgeOccurrences"][k] = union["edgeOccurrences"].get(k, 0) + v
            result["sets"][setname]["UNION"] = classify(union, core, inv, train_term)
    other = core_named if core is core_touched else core_touched
    result["coreAlternative"]["perSet"] = {}
    for setname, entries in problems.items():
        u2 = result["sets"][setname].get("UNION")
        if not u2:
            continue
        used = [t["decl"] for t in u2["table"]]
        result["coreAlternative"]["perSet"][setname] = {
            "reused": len(used),
            "headlineCore": sum(1 for x in used if x in core),
            "alternativeCore": sum(1 for x in used if x in other),
            "reclassified": sorted(x for x in used if (x in other) != (x in core)),
        }
    return result


def classify(m: dict, core: set, inv: dict, train_term: set = frozenset()) -> dict:
    """Split a problem's depth-1 reuse along both axes."""
    term = {tuple(e) for e in m["termEdges"]}
    expl = {tuple(e) for e in m["explicitEdges"]}
    simp = {tuple(e) for e in m["simpEdges"]}
    unused = {tuple(e) for e in m["namedUnusedEdges"]}

    def cell(edges, want_core):
        return sorted(e for e in edges if (e[1] in core) == want_core)

    used = sorted(decls_of(term))
    rows = []
    for d in used:
        d_edges = [e for e in term if e[1] == d]
        rows.append({
            "decl": d,
            "kind": inv.get(d, {}).get("kind", "unknown"),
            "tier": "core" if d in core else "intermediate",
            "consumers": len(d_edges),
            "occurrences": sum(m["edgeOccurrences"].get(f"{c}||{t}", 0) for c, t in d_edges),
            "explicitConsumers": sum(1 for e in d_edges if e in expl),
            "simpConsumers": sum(1 for e in d_edges if e in simp),
            "named": any(e in expl for e in d_edges),
        })
    rows.sort(key=lambda r: (-r["consumers"], r["decl"]))

    def dsplit(edges):
        ds = decls_of(edges)
        return {"core": sorted(d for d in ds if d in core),
                "intermediate": sorted(d for d in ds if d not in core)}

    def stmt(names):
        return [n for n in names if is_statement(inv.get(n, {}).get("kind", "?"))]

    core_used = [d for d in used if d in core]
    int_used = [d for d in used if d not in core]

    return {
        "id": m["id"],
        "modules": m["modules"],
        "importsLibrary": m.get("importsLibrary"),
        **{k: m[k] for k in
           ("ownDeclarations", "ownConsumers", "ownConstants", "ownProjections")},
        "edges": {
            "total": len(term),
            "core": len(cell(term, True)),
            "intermediate": len(cell(term, False)),
            "explicit": len(expl),
            "simp": len(simp),
            "explicit_core": len([e for e in expl if e[1] in core]),
            "explicit_intermediate": len([e for e in expl if e[1] not in core]),
            "simp_core": len([e for e in simp if e[1] in core]),
            "simp_intermediate": len([e for e in simp if e[1] not in core]),
            "namedNotInTerm": len(unused),
        },
        "decls": {
            "total": len(used),
            "core": len([d for d in used if d in core]),
            "intermediate": len([d for d in used if d not in core]),
            "explicitAnywhere": len([d for d in used if any(e in expl for e in term if e[1] == d)]),
            "simpOnly": len([d for d in used
                             if not any(e in expl for e in term if e[1] == d)]),
            "byTier": dsplit(term),
            "coreStatements": len(stmt(core_used)),
            "coreDefinitions": len(core_used) - len(stmt(core_used)),
            "intermediateStatements": len(stmt(int_used)),
            "intermediateDefinitions": len(int_used) - len(stmt(int_used)),
            "intermediateNeverTouchedInTraining":
                sorted(d for d in int_used if d not in train_term),
            # Named in the source, absent from the compiled term.  `table` below
            # is built from term edges only, so these declarations appear in no
            # row -- anything reconstructing "what this problem reached for"
            # from the table alone would silently drop them.
            "namedNotInTermDecls": sorted(decls_of(unused)),
            "explicit": dsplit(expl),
            "simp": dsplit(simp),
        },
        "table": rows,
    }


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("projects", nargs="*", help="project keys from the config file")
    ap.add_argument("--refresh", action="store_true", help="ignore the Lean-output cache")
    args = ap.parse_args()

    specs = json.loads(CONFIG.read_text())
    keys = args.projects or list(specs)
    if args.refresh:
        for f in (OUT / "cache").glob("*.json"):
            f.unlink()
    OUT.mkdir(parents=True, exist_ok=True)

    for k in keys:
        if k not in specs:
            print(f"unknown project {k!r}; have {list(specs)}", file=sys.stderr)
            return 2
        try:
            res = analyse(k, specs[k])
        except SystemExit as e:
            print(e, file=sys.stderr)
            continue
        # --- policy sensitivity: what if a structure's fields were counted as
        # part of the structure rather than as declarations of their own?
        # The Lean cache holds RAW names, so this re-measures everything in
        # Python with no second Lean run.
        if res.get("structureFields"):
            set_extra_fold(res["structureFields"])
            try:
                alt = analyse(k, specs[k])
            finally:
                set_extra_fold(None)
            def summarise(r):
                out = {
                    "libraryDeclarations": r["library"]["declarations"],
                    "libraryStatements": r["library"]["statements"],
                    "coreAPI": len(r["coreByKind"]["all"]),
                    "intermediate": len(r["intermediateByKind"]["all"]),
                    "trainSimpOnly": r["core"]["trainSimpOnly"],
                }
                for sn, entries in r["sets"].items():
                    u2 = entries.get("UNION")
                    if u2:
                        out[sn] = {"declsReused": u2["decls"]["total"],
                                   "core": u2["decls"]["core"],
                                   "intermediate": u2["decls"]["intermediate"],
                                   "edges": u2["edges"]["total"],
                                   "edgesExplicit": u2["edges"]["explicit"]}
                return out
            res["sensitivity"] = {
                "policy": "structure field projections folded into their structure",
                "foldedFields": sorted(res["structureFields"]),
                "asReported": summarise(res),
                "alternative": summarise(alt),
            }
        (OUT / f"{k}.json").write_text(json.dumps(res, indent=2) + "\n")
        print(f"wrote {OUT / f'{k}.json'}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
