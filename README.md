# reusability-metrics

Measure how reusable a **Lean 4 library** is, from what a set of **problems**
(theorems proved on top of it) actually depends on in their compiled proofs.

You give it a Lean project, the folder that is the library, and the files that
are the problems. It reads the compiled `.olean` files (not the source text) and
reports five numbers.

---

## The metrics

Notation: `L` = library declarations, `T` = problems.
`d_v` = number of problems that use declaration `v` **directly** (their own proof or
statement mentions it). `k_v` = number of problems that depend on `v` **directly or
through other library declarations**.

| Metric | Formula | Question it answers | Higher means |
|---|---|---|---|
| **TRD**: transitive reuse density | `Σ_v k_v / (\|T\|·\|L\|)` | What fraction of the library does an average problem stand on? | more of the library is load-bearing per problem |
| **DRE**: direct reuse efficiency | `Σ_v d_v / \|{v : d_v > 0}\|` | How many problems does each directly used declaration serve? | used declarations are shared, not one-offs |
| **uD**: direct unique deps | `100 · \|{v : d_v > 0}\| / \|L\|` | What % of the library does at least one problem call directly? | broader direct use |
| **uT**: transitive unique deps | `100 · \|{v : k_v > 0}\| / \|L\|` | What % of the library is needed by at least one problem? | less dead weight |
| **Hourglass** ⚠ | `1 − C_G / C_F` | Do a few declarations carry most of the problems' dependency paths? | stronger "narrow waist" |

Hourglass: `C_G` is the smallest set of library declarations lying on ≥ 90% of all
problem-to-leaf dependency paths (a *leaf* depends on no other library declaration).
`C_F` is the same count in a flattened graph where every path is replaced by a
direct problem→leaf edge.

> ⚠ **Hourglass does not scale.** It is computed exactly by listing every
> problem-to-leaf path, and the number of paths grows exponentially with depth.
> Small libraries (hundreds of declarations, a handful of problems) are fine.
> Libraries of thousands of declarations easily have 10¹¹–10¹² paths. Above
> `--max-paths` (default 1,000,000) Hourglass is reported as **undefined** with the
> path count, and all other metrics are still computed. Raising the limit much
> further runs out of memory.

DRE depends on `|T|`, so compare DRE only between runs on the **same problem set**.
TRD divides by `|L|`, so a larger library scores lower for the same absolute use.

---

## Quick start

Requires a Lean toolchain ([elan](https://github.com/leanprover/elan)) and Python ≥ 3.10.
No Python packages are needed.

```bash
cd example && lake build && cd ..

python3 make_config.py --config config.json --name example \
    --root example --library MyLib --problems 'Problems/*.lean'

python3 run.py config.json example
```

```
  problems |T|               3
  library declarations |L|   6
  TRD                        0.4444
  DRE                        1.500
  direct unique deps uD      66.7%
  transitive unique deps uT  83.3%
  Hourglass                  0.000
```

Checking it by hand: `MyLib` has 6 declarations. Each of the 3 problems uses
`double` plus one theorem, and two of those theorems use `double_eq`. So
`Σk = 3+2+1+1+1+0 = 8`, TRD = 8/(3·6), DRE = 6/4, 4 of 6 are used directly and
5 of 6 transitively. `double_zero` is used by nothing. `Nat.le_double` sits
outside the `MyLib` namespace but is still library, because it is compiled
from a library file.

---

## Run it on your own repo

### 1. Build everything

```bash
cd /path/to/lean/project
lake exe cache get    # if it uses Mathlib
lake build
```

The library **and every problem** must have a compiled `.olean`. A `lean_lib` with
default `roots` only builds modules its root file imports. Problem files not
imported anywhere are skipped silently, so build them explicitly:
`lake build Problems.P1 Problems.P2 …`. A problem that does not compile cannot be
measured; remove it from the config.

### 2. Write the config

One problem per file:

```bash
python3 make_config.py --config config.json --name myproj \
    --root /path/to/lean/project --library MyLib --problems 'Problems/**/*.lean'
```

If a problem is spread over several files (e.g. statement and proof), attach the
extra files. `{stem}` is the problem file's name:

```bash
    --attach 'Problems/Specifications/{stem}'
```

Or edit the JSON directly. Module paths are relative to `root`, without `.lean`;
`Dir/**` means every module under `Dir/`.

```json
{
  "myproj": {
    "root": "/path/to/lean/project",
    "libdir": "MyLib",
    "sets": {
      "test":  { "P1": ["Problems/P1"], "P2": ["Problems/P2", "Problems/Specs/P2"] },
      "train": { "P7": ["Problems/P7", "Helpers/P7/**"] }
    }
  }
}
```

Only modules listed for a problem count as that problem's code. Code that is in
neither the library nor a problem (a shared helper folder, say) is ignored, and
so is any library use that happens *through* it. To count it, attach its
modules to the problems that import it.

### 3. Run

```bash
python3 run.py config.json myproj --set test --jobs 16
```

| Option | Default | |
|---|---|---|
| `--set` | `test` | which problem set to score |
| `--jobs` | 8 | Lean processes in parallel (one per problem) |
| `--out` | `./out` | results and cache |
| `--refresh` | | discard cached Lean output (do this after rebuilding the project) |
| `--lean-timeout` | 1800 | seconds per Lean process |
| `--max-paths` | 1000000 | Hourglass limit; above it Hourglass is undefined |
| `--tau` | `9/10` | Hourglass coverage threshold |
| `--edges` | `all` | library-internal edges to follow: `all`, `value` (proofs) or `type` (statements) |

### 4. Read the result

The summary is printed. The full record is
`out/<project>_reusability_metrics_<set>.json`:

* `scores`: TRD, DRE, nDRE (= DRE/|T|), uD, uT, Hourglass, MED (an extra diagnostic)
* `inputs`: |T|, |L|, direct and transitive pair counts, leaves, path count
* `metricDetails`: numerators and denominators; Hourglass cores or the reason it is undefined
* `diagnostics.perProblem`: direct and transitive declaration counts per problem

`out/<project>.json` lists the library inventory and every problem's direct
dependencies, if you need to see *which* declarations were used.

Cost: one Lean process per problem, each loading the whole library. A
1,500-problem project with a 3,000-module library takes about an hour with
`--jobs 40`, plus a few GB of cache.

---

## What exactly is counted

* **Library**: every constant compiled from a module under `libdir`, whatever its
  namespace. That includes lemmas the library adds to Mathlib's namespaces.
  Library code that shares a namespace with non-library code is not confused with it.
* **A declaration** is a hand-written one. Compiler-generated constants are
  folded onto the declaration they belong to and are not counted separately:
  `foo._proof_1`, `foo.eq_1`, `foo.match_2`, `S.mk`, `S.rec`, `S.casesOn`, and
  private-name mangling. Using `S.mk` counts as using `S`. Structure **fields** and
  **instances** count as declarations. A small residue of generated lemmas
  (`foo.congr_simp`, `@[ext]` lemmas) is counted too, about 1% of a library.
* **Direct use**: the declaration appears in the elaborated statement or proof
  term of any constant compiled from the problem's modules. That includes
  lemmas inserted by tactics (`simp`, `exact?`, instances), not only names
  written in the source.
* **Transitive use**: the closure over the library's own dependency graph
  (statement and proof edges, `--edges all`).

---

## How it works

```
 .olean files ──► src/edges.lean ──► src/measure.py ──► src/internal.py ──► src/reusability_metrics.py
                  raw constant       problem → library   library → library    the metrics
                  references         edges + inventory   graph
```

| File | Role |
|---|---|
| `run.py` | entry point: parallel extraction, then the steps below |
| `make_config.py` | writes the config from a glob of problem files |
| `src/edges.lean` | Lean program: lists each constant's references, read from compiled terms |
| `src/names.py` | the single naming policy: what folds onto what, what is library |
| `src/measure.py` | per-problem direct edges and the library inventory |
| `src/internal.py` | the library's internal dependency graph |
| `src/reusability_metrics.py` | the metrics (exact Hourglass with branch-and-bound) |
| `src/ilean_refs.py` | source-level references from `.ilean` (used for authored names) |
| `example/` | the tiny Lean project from the quick start |
| `tests/` | `python3 -m unittest discover tests` |

`measure.py` also computes a "core API vs intermediate" split when the config
has a `train` set. The metrics do not use it.

---

## Validation

* Unit tests check every formula on hand-computed graphs, plus the naming rules
  and the example end to end.
* Tested with Lean `v4.33.0-rc1` (Mathlib and non-Mathlib projects).
