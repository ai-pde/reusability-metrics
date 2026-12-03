"""Name-folding policy for Lean declaration names.

One place, so every count in this toolkit is over the same set of names.

Lean emits many constants that are not authored declarations: elaboration
auxiliaries (`foo._proof_1`, `foo._simp_1_3`, `foo.eq_1`, `foo.match_2`) and
kernel companions of an inductive/structure (`S.rec`, `S.casesOn`, `S.mk`,
`S.noConfusion`, …).  Folding maps each of those onto the authored declaration
it belongs to, so that

  * the inventory counts authored declarations, and
  * a reference to `S.mk` counts as a reference to `S`,

rather than either inflating the library or silently dropping a real use.
Structure *projections* (`Point.x`) are authored API and are NOT folded.
"""
from __future__ import annotations
import re

# name components that mark everything from that point on as machine-generated
_INTERNAL_EXACT = {
    "eq", "match", "proof", "rec", "sunfold", "ibelow", "below",
    "brecOn", "binductionOn", "casesOn", "recOn", "noConfusion",
    "noConfusionType", "injEq", "sizeOf_spec", "eq_def", "eq_unfold",
    "mk", "toCtorIdx", "induct", "fun_cases", "ctorIdx",
}
_INTERNAL_NUMBERED = re.compile(r"^(eq_|match_|proof_|simp_|def_|congr_)\d+$")


def _is_internal(comp: str) -> bool:
    if comp.startswith("_"):
        return True
    if comp in _INTERNAL_EXACT:
        return True
    return bool(_INTERNAL_NUMBERED.match(comp))


_PRIVATE = re.compile(r"^_private\.(?:.+?)\.\d+\.(.+)$")


def user_name(name: str) -> str:
    """`_private.MyLib.Basic.0.MyLib.foo` -> `MyLib.foo`.

    Mirrors Lean's `privateToUserName?`.  Applied before every scope test and
    before folding: a naive namespace-prefix test on the raw name silently
    drops every private declaration.
    """
    m = _PRIVATE.match(name)
    return m.group(1) if m else name


_EXTRA_FOLD: dict[str, str] = {}


def set_extra_fold(mapping: dict[str, str] | None) -> None:
    """Install an extra, caller-supplied fold applied after the standard one.

    Used to answer "what if a structure's field projections were counted as part
    of the structure rather than as declarations of their own?" without a second
    code path — every count in the toolkit goes through `fold`, so setting this
    re-measures everything under the alternative policy.
    """
    global _EXTRA_FOLD
    _EXTRA_FOLD = dict(mapping or {})


_AUTHORED: set[str] = set()


def set_authored(names) -> None:
    """Names the library SOURCE declares as theorem/def/opaque/axiom.

    `fold` recognises machine-generated constants by the spelling of a name
    component, so without this an authored theorem that happens to be called
    `….eq` or `….below` would be folded onto its parent. That is wrong, and for
    a structure it is harmful: the theorem's proof uses the structure's fields,
    the fields' types use the structure, and the folded graph gets a cycle.
    Installed names are never folded away; their own auxiliaries fold onto them.
    """
    global _AUTHORED
    _AUTHORED = set(names or ())


def fold(name: str) -> str:
    """Fold a constant name onto the authored declaration it belongs to."""
    comps = user_name(name).split(".")
    start = 0
    if _AUTHORED and any(_is_internal(c) for c in comps):
        # keep the longest authored prefix, then fold what follows it
        for i in range(len(comps), 0, -1):
            if ".".join(comps[:i]) in _AUTHORED:
                start = i
                break
    kept: list[str] = comps[:start]
    for c in comps[start:]:
        if _is_internal(c):
            break
        kept.append(c)
    r = ".".join(kept) if kept else name
    return _EXTRA_FOLD.get(r, r)


def is_aux(name: str) -> bool:
    """True when `name` is not itself an authored declaration."""
    return fold(name) != name


_LIBRARY: set[str] | None = None


def set_library(user_names) -> None:
    """Install the user names of every constant compiled from a library module.

    From then on a (folded) name is "in the library" iff it is one of them,
    instead of iff it carries the `ns.` prefix. A namespace test fails both ways
    on real projects: a library spread over many top-level namespaces (or adding
    lemmas to Mathlib's) is under-counted, and non-library code that declares
    into the library's namespace is mistaken for library code.
    """
    global _LIBRARY
    _LIBRARY = set(user_names) if user_names is not None else None


def in_ns(name: str, ns: str) -> bool:
    if _LIBRARY is not None:
        return name in _LIBRARY
    return name == ns or name.startswith(ns + ".")


STATEMENT_KINDS = {"theorem", "axiom"}


def is_statement(kind: str) -> bool:
    """A *statement* is a proposition the library proves; everything else
    (def/abbrev/structure/instance/…) is *vocabulary*."""
    return kind in STATEMENT_KINDS


# The fold used by earlier counters: it strips only
# `_`-prefixed components and `eq`/`match`/`proof`/`rec`/`eq_N`/… , so the
# kernel companions of a structure survive as if authored.  Kept here so the
# difference between the two denominators can be reported rather than asserted.
_LEGACY_EXACT = {"eq", "match", "proof", "rec", "sunfold", "ibelow", "below"}
_LEGACY_NUMBERED = re.compile(r"^(eq_|match_|proof_)\d+$")


def legacy_fold(name: str) -> str:
    kept: list[str] = []
    for c in user_name(name).split("."):
        if c.startswith("_") or c in _LEGACY_EXACT or _LEGACY_NUMBERED.match(c):
            break
        kept.append(c)
    return ".".join(kept) if kept else name
