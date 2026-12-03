"""Explicit source-level references, read from Lean's `.ilean` files.

`.ilean` is the index the Lean language server writes next to each `.olean`.
It records every *syntactic identifier in the source* together with the
constant it elaborated to, the source range, and the enclosing top-level
declaration.  That is exactly the notion of "the name is mentioned": a name a
human wrote appears here; a lemma that `simp`, `fun_prop`, `positivity`,
`norm_num` or instance resolution pulled in does not, because there is no
identifier in the source for it.

This is strictly better than grepping the text: it resolves `open`-ed bare
names and dot-notation (`h.IsBounded` → `MyLib.Shape.IsBounded`) through
the elaborator, and it never matches a name that occurs only in a comment or a
docstring.

Format (ilean version 5):

    {"decls": {declName: [range…]},
     "references": {"{\\"c\\":{\\"m\\": module, \\"n\\": constName}}":
                       {"definition": range|null,
                        "usages": [[sl, sc, el, ec, parentDecl], …]}}}
"""
from __future__ import annotations
import json
from pathlib import Path

from names import fold, in_ns, user_name


def parse(path: Path) -> dict:
    """-> {'module': str, 'decls': [names], 'refs': [ {const, parent, line, col} ]}"""
    d = json.loads(Path(path).read_text())
    # `.ilean` keeps the mangled name of a private declaration
    # (`_private.Problems.P1.0.Problems.P1.foo`); normalise it, or every private
    # declaration reads as a different consumer than the one the .olean reports.
    out = {"module": d.get("module", ""),
           "decls": sorted({user_name(k) for k in d.get("decls", {})}),
           "refs": []}
    for key, body in d.get("references", {}).items():
        try:
            k = json.loads(key)
        except json.JSONDecodeError:
            continue
        const = k.get("c", {}).get("n") if isinstance(k.get("c"), dict) else None
        if not const:
            continue                     # fvars, and anything not a constant
        for u in body.get("usages", []):
            parent = u[4] if len(u) > 4 else None
            out["refs"].append(
                {"const": const, "parent": parent, "line": u[0], "col": u[1]})
    return out


def authored_declarations(ilean_paths) -> set:
    """The top-level declarations a module's SOURCE declares.

    `.ilean` records one entry per declaration the user wrote, with its source
    range — so this is authored content by construction, unlike the module's
    constant count, which also carries elaboration auxiliaries (`._proof_1`,
    `.eq_1`, `._simp_1_3`) and the field projections of any `structure`.
    """
    out = set()
    for p in ilean_paths:
        p = Path(p)
        if p.is_file():
            out |= set(parse(p)["decls"])
    return out


def named_edges(ilean_paths, ns: str) -> tuple[set, dict]:
    """Explicit (consumer, library declaration) pairs, folded.

    Returns (edges, occurrences) where `edges` is a set of (consumer, target)
    folded-name pairs and `occurrences` maps a pair to how many identifiers in
    the source produced it.  A reference whose enclosing declaration is unknown
    is attributed to the consumer `"<module>"`.
    """
    edges, occ = set(), {}
    for p in ilean_paths:
        p = Path(p)
        if not p.is_file():
            continue
        info = parse(p)
        mod = info["module"]
        for r in info["refs"]:
            tgt = fold(r["const"])
            if not in_ns(tgt, ns):
                continue
            parent = fold(r["parent"]) if r["parent"] else f"<{mod}>"
            if in_ns(parent, ns):
                continue      # a library file referring to itself is not reuse
            key = (parent, tgt)
            edges.add(key)
            occ[key] = occ.get(key, 0) + 1
    return edges, occ
