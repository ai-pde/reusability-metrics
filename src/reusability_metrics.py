#!/usr/bin/env python3
"""Compute graph-based reusability metrics of a Lean library against a problem set.

Scores (see README.md for the definitions):
  TRD        transitive reuse density
  DRE        direct reuse efficiency (and nDRE = DRE / |T|)
  uD, uT     % of the library used directly / transitively by at least one problem
  Hourglass  path-concentration score (exact; infeasible on large graphs, see below)
  MED        extra diagnostic, not one of the headline metrics

Inputs (produced by measure.py and internal.py; `--prepare-inputs` runs them):
* ``measure.py``: the folded library inventory and the direct problem -> library
  edges extracted from compiled Lean terms.
* ``internal.py``: the folded library -> library dependency graph.

No source-name heuristic is used here.  A direct edge ``problem -> declaration``
exists when at least one declaration compiled from that problem has the library
declaration in its type or value.  Multiple consumer declarations inside one
problem are collapsed because T is the set of *problems*, not the set of Lean
declarations.

The Hourglass score is exact for the materialized path multiset.  We enumerate
every test-to-leaf path, preserving path multiplicity, remove duplicate and
dominated candidate coverage sets, and use branch-and-bound to prove the
minimum library-restricted core cardinality.  ``--max-paths`` prevents a
path-explosive graph from exhausting memory.  When the graph has more paths
than that (libraries of thousands of declarations easily reach 10^11), the
Hourglass is reported as undefined with the reason and every other metric is
still computed.

Normally run through ../run.py.  Directly::

    REUSE_CONFIG=config.json python3 reusability_metrics.py PROJECT --set test --prepare-inputs

Results are written to ``out/<project>_reusability_metrics_<set>.json``.
"""
from __future__ import annotations

import argparse
import heapq
import json
import math
import os
import subprocess
import sys
from collections import Counter
from fractions import Fraction
from pathlib import Path


HERE = Path(__file__).resolve().parent
OUT = Path(os.environ.get("REUSE_OUT", HERE / "out")).resolve()
PROJECTS = Path(os.environ.get("REUSE_CONFIG", HERE / "projects.json")).resolve()


class MetricsError(RuntimeError):
    """An invalid or incomplete metrics input."""


def parse_tau(text: str) -> Fraction:
    """Parse tau exactly so ceil(tau * |paths|) is not float-sensitive."""
    try:
        value = Fraction(text)
    except (ValueError, ZeroDivisionError) as exc:
        raise argparse.ArgumentTypeError(f"invalid threshold {text!r}") from exc
    if not 0 < value <= 1:
        raise argparse.ArgumentTypeError("threshold must satisfy 0 < tau <= 1")
    return value


def positive_int(text: str) -> int:
    try:
        value = int(text)
    except ValueError as exc:
        raise argparse.ArgumentTypeError(f"expected an integer, got {text!r}") from exc
    if value <= 0:
        raise argparse.ArgumentTypeError("value must be positive")
    return value


def ceil_fraction_times(value: Fraction, count: int) -> int:
    return (value.numerator * count + value.denominator - 1) // value.denominator


def topological_order(universe: set[str], succ: dict[str, tuple[str, ...]]) -> list[str]:
    """Return consumer-before-dependency order, rejecting a non-DAG input."""
    incoming = {name: 0 for name in universe}
    for name in universe:
        for dep in succ[name]:
            incoming[dep] += 1

    ready = [name for name, degree in incoming.items() if degree == 0]
    heapq.heapify(ready)
    order: list[str] = []
    while ready:
        name = heapq.heappop(ready)
        order.append(name)
        for dep in succ[name]:
            incoming[dep] -= 1
            if incoming[dep] == 0:
                heapq.heappush(ready, dep)

    if len(order) != len(universe):
        unresolved = sorted(name for name, degree in incoming.items() if degree > 0)
        raise MetricsError(
            "the folded library dependency graph is not a DAG; "
            f"{len(unresolved)} nodes remain in or downstream of a cycle "
            f"(for example {unresolved[:5]})"
        )
    return order


def transitive_closure(seeds: set[str], succ: dict[str, tuple[str, ...]]) -> set[str]:
    reached = set(seeds)
    stack = list(seeds)
    while stack:
        name = stack.pop()
        for dep in succ[name]:
            if dep not in reached:
                reached.add(dep)
                stack.append(dep)
    return reached


def path_counts(
    order: list[str],
    succ: dict[str, tuple[str, ...]],
    direct: dict[str, set[str]],
) -> tuple[dict[str, int], dict[str, int]]:
    """Count paths without materializing them; leaves have one empty suffix."""
    from_node: dict[str, int] = {}
    for name in reversed(order):  # dependencies before their consumers
        from_node[name] = (
            sum(from_node[dep] for dep in succ[name]) if succ[name] else 1
        )
    per_problem = {
        problem: sum(from_node[name] for name in seeds)
        for problem, seeds in direct.items()
    }
    return from_node, per_problem


def enumerate_paths(
    direct: dict[str, set[str]],
    succ: dict[str, tuple[str, ...]],
    expected_count: int,
    max_paths: int,
) -> list[tuple[str, tuple[str, ...]]]:
    """Materialize (problem, library-node path), retaining every path instance."""
    if expected_count > max_paths:
        raise MetricsError(
            f"the graph has {expected_count:,} test-to-leaf paths, above the "
            f"--max-paths limit of {max_paths:,}; raise the limit if this exact "
            "path-multiset computation is intentional"
        )

    paths: list[tuple[str, tuple[str, ...]]] = []
    for problem in sorted(direct):
        for seed in sorted(direct[problem], reverse=True):
            stack = [(seed, (seed,))]
            while stack:
                name, path = stack.pop()
                deps = succ[name]
                if not deps:
                    paths.append((problem, path))
                    continue
                for dep in reversed(deps):
                    stack.append((dep, path + (dep,)))

    if len(paths) != expected_count:
        raise MetricsError(
            "internal error: dynamic and materialized path counts disagree "
            f"({expected_count} != {len(paths)})"
        )
    return paths


def coverage_masks(
    paths: list[tuple[str, tuple[str, ...]]],
) -> dict[str, int]:
    masks: dict[str, int] = {}
    for index, (_problem, path) in enumerate(paths):
        bit = 1 << index
        for name in path:
            masks[name] = masks.get(name, 0) | bit
    return masks


def reduce_candidates(masks: dict[str, int]) -> tuple[list[tuple[str, int]], dict]:
    """Drop equal and subset coverage masks without changing the optimum size."""
    representative: dict[int, str] = {}
    for name in sorted(masks):
        mask = masks[name]
        if mask:
            representative.setdefault(mask, name)

    unique = sorted(
        ((name, mask) for mask, name in representative.items()),
        key=lambda item: (-item[1].bit_count(), item[0]),
    )
    kept: list[tuple[str, int]] = []
    for name, mask in unique:
        # A candidate covered by another candidate can always be replaced by
        # that superset at the same cardinality.  Equal masks were removed above.
        if any((mask | other_mask) == other_mask for _, other_mask in kept):
            continue
        kept.append((name, mask))

    return kept, {
        "rawCandidates": sum(1 for mask in masks.values() if mask),
        "uniqueCoverageCandidates": len(unique),
        "undominatedCandidates": len(kept),
    }


def greedy_cover(
    candidates: list[tuple[str, int]], target: int
) -> tuple[list[int], int]:
    """Produce a feasible upper bound; this is not the reported optimum proof."""
    covered = 0
    chosen: list[int] = []
    available = set(range(len(candidates)))
    while covered.bit_count() < target:
        best = max(
            available,
            key=lambda index: (
                (candidates[index][1] & ~covered).bit_count(),
                -index,
            ),
        )
        gain = (candidates[best][1] & ~covered).bit_count()
        if gain == 0:
            raise MetricsError("candidate declarations cannot cover the target path weight")
        chosen.append(best)
        covered |= candidates[best][1]
        available.remove(best)
    return chosen, covered


def feasible_core(
    candidates: list[tuple[str, int]], target: int, budget: int
) -> tuple[list[int] | None, int]:
    """Find a core using at most budget declarations, or prove none exists."""
    suffix_union = [0] * (len(candidates) + 1)
    for index in range(len(candidates) - 1, -1, -1):
        suffix_union[index] = suffix_union[index + 1] | candidates[index][1]

    calls = 0

    def search(start: int, slots: int, covered: int, chosen: list[int]):
        nonlocal calls
        calls += 1
        covered_count = covered.bit_count()
        if covered_count >= target:
            return chosen
        if slots == 0 or start == len(candidates):
            return None
        if (covered | suffix_union[start]).bit_count() < target:
            return None

        missing = target - covered_count
        gains = sorted(
            (
                (candidates[index][1] & ~covered).bit_count()
                for index in range(start, len(candidates))
            ),
            reverse=True,
        )
        # The sum ignores overlap, so it is an optimistic (safe) upper bound.
        if sum(gains[:slots]) < missing:
            return None

        for index in range(start, len(candidates)):
            expanded = covered | candidates[index][1]
            if expanded == covered:
                continue
            answer = search(index + 1, slots - 1, expanded, chosen + [index])
            if answer is not None:
                return answer
        return None

    return search(0, budget, 0, []), calls


def minimum_original_core(
    masks: dict[str, int], target: int
) -> tuple[list[str], int, dict]:
    candidates, reduction = reduce_candidates(masks)
    if not candidates:
        raise MetricsError("no library declaration lies on a test-to-leaf path")

    greedy, greedy_mask = greedy_cover(candidates, target)
    largest = candidates[0][1].bit_count()
    lower_bound = math.ceil(target / largest)
    search_calls: dict[str, int] = {}
    answer: list[int] | None = None
    for budget in range(lower_bound, len(greedy) + 1):
        answer, calls = feasible_core(candidates, target, budget)
        search_calls[str(budget)] = calls
        if answer is not None:
            break
    if answer is None:  # The greedy solution makes this unreachable.
        raise MetricsError("internal error: exact core search lost its feasible upper bound")

    selected_mask = 0
    for index in answer:
        selected_mask |= candidates[index][1]
    details = {
        **reduction,
        "initialLowerBound": lower_bound,
        "greedyUpperBound": len(greedy),
        "greedyCoveredPaths": greedy_mask.bit_count(),
        "branchAndBoundCalls": search_calls,
        "exact": True,
    }
    return sorted(candidates[index][0] for index in answer), selected_mask.bit_count(), details


def minimum_flattened_core(
    paths: list[tuple[str, tuple[str, ...]]], target: int
) -> tuple[list[str], int, dict[str, int]]:
    """Leaves cover disjoint path groups, so descending weight is exact."""
    weights = Counter(path[-1] for _problem, path in paths)
    ranked = sorted(weights.items(), key=lambda item: (-item[1], item[0]))
    selected: list[str] = []
    covered = 0
    for leaf, weight in ranked:
        selected.append(leaf)
        covered += weight
        if covered >= target:
            break
    if covered < target:
        raise MetricsError("flattened leaves cannot cover the target path weight")
    return selected, covered, dict(sorted(weights.items()))


def histogram(values: dict[str, int]) -> dict[str, int]:
    return {
        str(fan_in): count
        for fan_in, count in sorted(Counter(values.values()).items())
    }


def compute_metrics(
    universe: set[str],
    succ: dict[str, tuple[str, ...]],
    direct: dict[str, set[str]],
    tau: Fraction,
    max_paths: int,
) -> dict:
    """Pure graph computation, independent of the on-disk input schema."""
    if not universe:
        raise MetricsError("the library inventory is empty")
    if not direct:
        raise MetricsError("the test-problem set is empty")

    unknown_sources = set(succ) - universe
    missing_sources = universe - set(succ)
    unknown_targets = {
        dep for deps in succ.values() for dep in deps if dep not in universe
    }
    unknown_direct = {
        dep for deps in direct.values() for dep in deps if dep not in universe
    }
    if unknown_sources or missing_sources or unknown_targets or unknown_direct:
        raise MetricsError(
            "the graph and inventory disagree: "
            f"unknown graph sources={sorted(unknown_sources)[:3]}, "
            f"missing graph sources={sorted(missing_sources)[:3]}, "
            f"unknown graph targets={sorted(unknown_targets)[:3]}, "
            f"unknown direct targets={sorted(unknown_direct)[:3]}"
        )

    test_count, library_count = len(direct), len(universe)

    direct_fan_in = {name: 0 for name in universe}
    transitive_fan_in = {name: 0 for name in universe}
    per_problem: dict[str, dict] = {}
    reached_union: set[str] = set()
    for problem in sorted(direct):
        for name in direct[problem]:
            direct_fan_in[name] += 1
        reached = transitive_closure(direct[problem], succ)
        reached_union |= reached
        for name in reached:
            transitive_fan_in[name] += 1
        per_problem[problem] = {
            "directDeclarations": len(direct[problem]),
            "transitivelyReachedDeclarations": len(reached),
        }

    transitive_events = sum(transitive_fan_in.values())
    med_numerator = sum(value * (value - 1) for value in transitive_fan_in.values())
    direct_events = sum(direct_fan_in.values())
    active_direct = sum(value > 0 for value in direct_fan_in.values())

    # Only the reachable subgraph can occur in P_G.  Folded Lean inventories can
    # contain an unrelated recursive/mutual cycle; rejecting that would prevent
    # scoring even though it contributes no test-to-leaf path.  A reachable
    # cycle is still rejected here, since then P_G would not be a finite DAG.
    relevant_succ = {name: succ[name] for name in reached_union}
    order = topological_order(reached_union, relevant_succ)
    _from_node, per_problem_paths = path_counts(order, relevant_succ, direct)
    total_paths = sum(per_problem_paths.values())
    for problem, count in per_problem_paths.items():
        per_problem[problem]["testToLeafPaths"] = count

    leaves = {name for name in universe if not succ[name]}
    reached_leaves = {name for name in leaves if transitive_fan_in[name] > 0}

    hourglass = None
    hourglass_diagnostics = None
    # An infeasible exact Hourglass (too many paths) must not discard the other metrics.
    try:
        hourglass, hourglass_diagnostics = _hourglass(direct, relevant_succ, total_paths, tau, max_paths)
    except MetricsError as exc:
        hourglass_diagnostics = {"error": str(exc), "totalPaths": total_paths}
    return _assemble(test_count, library_count, transitive_events, med_numerator,
                     direct_events, active_direct, leaves, reached_leaves, reached_union,
                     total_paths, hourglass, hourglass_diagnostics, per_problem,
                     direct_fan_in, transitive_fan_in)


def _hourglass(direct, relevant_succ, total_paths, tau, max_paths):
    """Exact Hourglass: C_G by branch-and-bound over path coverage, C_F by leaf weight."""
    hourglass = None
    hourglass_diagnostics = None
    if total_paths:
        target = ceil_fraction_times(tau, total_paths)
        paths = enumerate_paths(direct, relevant_succ, total_paths, max_paths)
        masks = coverage_masks(paths)
        original, original_covered, solver = minimum_original_core(masks, target)
        flattened, flattened_covered, leaf_weights = minimum_flattened_core(paths, target)
        original_size, flattened_size = len(original), len(flattened)
        if not 0 < original_size <= flattened_size:
            raise MetricsError(
                "hourglass core invariant failed: expected "
                f"0 < C_G <= C_F, got {original_size} and {flattened_size}"
            )
        hourglass = 1.0 - original_size / flattened_size
        hourglass_diagnostics = {
            "threshold": float(tau),
            "thresholdFraction": str(tau),
            "targetPaths": target,
            "totalPaths": total_paths,
            "originalCoreSize": original_size,
            "flattenedCoreSize": flattened_size,
            "originalCoreDeclarations": original,
            "flattenedCoreLeaves": flattened,
            "originalCoreCoveredPaths": original_covered,
            "flattenedCoreCoveredPaths": flattened_covered,
            "leafPathWeights": leaf_weights,
            "solver": solver,
        }
    return hourglass, hourglass_diagnostics


def _assemble(test_count, library_count, transitive_events, med_numerator,
              direct_events, active_direct, leaves, reached_leaves, reached_union,
              total_paths, hourglass, hourglass_diagnostics, per_problem,
              direct_fan_in, transitive_fan_in):
    """Score formulas and the result record of compute_metrics."""
    trd_denominator = test_count * library_count
    dre_denominator = active_direct
    normalized_dre_denominator = test_count * active_direct
    trd = transitive_events / trd_denominator
    med = med_numerator / transitive_events if transitive_events else None
    dre = direct_events / dre_denominator if dre_denominator else None
    normalized_dre = (
        direct_events / normalized_dre_denominator
        if normalized_dre_denominator
        else None
    )

    return {
        "scores": {
            "TRD": trd,
            "MED": med,
            "Hourglass": hourglass,
            "DRE": dre,
            "nDRE": normalized_dre,
            "uD": 100.0 * active_direct / library_count,
            "uT": 100.0 * len(reached_union) / library_count,
        },
        "inputs": {
            "testProblems": test_count,
            "libraryDeclarations": library_count,
            "directReusePairs": direct_events,
            "transitiveReusePairs": transitive_events,
            "leafDeclarations": len(leaves),
            "reachedLeafDeclarations": len(reached_leaves),
            "testReachableDeclarations": len(reached_union),
            "testUnreachableDeclarations": library_count - len(reached_union),
            "testToLeafPaths": total_paths,
        },
        "metricDetails": {
            "TRD": {
                "numerator": transitive_events,
                "denominator": trd_denominator,
            },
            "MED": {
                "numerator": med_numerator,
                "denominator": transitive_events,
            },
            "Hourglass": hourglass_diagnostics,
            "DRE": {
                "numerator": direct_events,
                "activeDirectDeclarations": active_direct,
                "denominator": dre_denominator,
                "normalizedDenominator": normalized_dre_denominator,
            },
        },
        "diagnostics": {
            "perProblem": per_problem,
            "directFanInHistogram": histogram(direct_fan_in),
            "transitiveFanInHistogram": histogram(transitive_fan_in),
        },
    }


def read_projects() -> dict:
    return json.loads(PROJECTS.read_text())


def prepare_inputs(project: str, refresh: bool) -> None:
    """Run the existing extractors; refresh only this project's raw caches."""
    if refresh:
        cache_dir = OUT / "cache"
        if cache_dir.is_dir():
            for cache in cache_dir.glob(f"{project}_*.json"):
                cache.unlink()

    measure_cmd = [sys.executable, str(HERE / "measure.py"), project]
    internal_cmd = [sys.executable, str(HERE / "internal.py"), project]
    if refresh:
        internal_cmd.append("--refresh")
    subprocess.run(measure_cmd, cwd=HERE, check=True)
    subprocess.run(internal_cmd, cwd=HERE, check=True)


def load_graph(project: str, setname: str, edge_policy: str, specs: dict):
    measure_path = OUT / f"{project}.json"
    internal_path = OUT / f"{project}_internal.json"
    missing = [path.name for path in (measure_path, internal_path) if not path.is_file()]
    if missing:
        raise MetricsError(
            f"missing {', '.join(missing)}; run this command with --prepare-inputs"
        )

    measured = json.loads(measure_path.read_text())
    internal = json.loads(internal_path.read_text())
    if measured.get("project") != project or internal.get("project") != project:
        raise MetricsError("input JSON project names do not match the requested project")
    if setname not in specs[project].get("sets", {}):
        available = ", ".join(specs[project].get("sets", {}))
        raise MetricsError(f"project has no set {setname!r}; available sets: {available}")
    if setname not in measured.get("sets", {}):
        raise MetricsError(
            f"{measure_path.name} has no set {setname!r}; rerun with --prepare-inputs"
        )

    expected_problems = set(specs[project]["sets"][setname])
    measured_problems = set(measured["sets"][setname]) - {"UNION"}
    if measured_problems != expected_problems:
        raise MetricsError(
            "the measured problem set is incomplete or stale: "
            f"missing={sorted(expected_problems - measured_problems)}, "
            f"unexpected={sorted(measured_problems - expected_problems)}; "
            "build the configured Lean modules and rerun with --refresh-inputs"
        )

    universe = set(measured.get("inventory", {}))
    rows = internal.get("rows", {})
    if set(rows) != universe:
        raise MetricsError(
            f"{internal_path.name} is stale against {measure_path.name}: "
            f"graph-only={len(set(rows) - universe)}, "
            f"inventory-only={len(universe - set(rows))}; rerun with --refresh-inputs"
        )

    edge_key = {"all": "deps", "value": "valueDeps", "type": "typeDeps"}[edge_policy]
    # A dependency target can legitimately fall outside the inventory: a
    # `private def` that a public declaration's TYPE mentions is reachable as an
    # edge target while never entering the pool inventory under its own name.
    # (Seen in practice: 3 of 24,707 edges in one large library.) Dropping them keeps the
    # graph consistent with the denominator; the count is reported so the drop
    # is never silent. Unknown *sources* are still fatal — those mean a stale
    # graph, which is the failure this check exists for.
    succ = {
        name: tuple(sorted(d for d in row.get(edge_key, []) if d in universe))
        for name, row in rows.items()
    }
    dangling = {d for row in rows.values() for d in row.get(edge_key, [])
                if d not in universe}
    if dangling:
        print(f"note: dropped {len(dangling)} dependency target(s) outside the "
              f"inventory (private declarations exposed only through a type): "
              f"{', '.join(sorted(dangling)[:5])}"
              f"{' …' if len(dangling) > 5 else ''}", file=sys.stderr)
    direct = {
        problem: {row["decl"] for row in data.get("table", [])}
        for problem, data in measured["sets"][setname].items()
        if problem != "UNION"
    }
    return universe, succ, direct, measure_path, internal_path


def render_number(value: float | None) -> str:
    return "undefined" if value is None else f"{value:.10g}"


def main() -> int:
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument("projects", nargs="+", help="project keys from the config file")
    parser.add_argument(
        "--set", dest="setname", default="test",
        help="problem set to score (default: test)",
    )
    parser.add_argument(
        "--edges", choices=("all", "value", "type"), default="all",
        help="library-internal dependency edges to follow (default: all)",
    )
    parser.add_argument(
        "--tau", type=parse_tau, default=Fraction(9, 10),
        help="hourglass path-coverage threshold (default: 0.9)",
    )
    parser.add_argument(
        "--max-paths", type=positive_int, default=1_000_000,
        help="exact hourglass path-materialization limit (default: 1000000)",
    )
    parser.add_argument(
        "--prepare-inputs", action="store_true",
        help="run existing measure.py and internal.py before scoring",
    )
    parser.add_argument(
        "--refresh-inputs", action="store_true",
        help="refresh only these projects' raw dependency caches, then prepare",
    )
    parser.add_argument(
        "--output-dir", type=Path, default=OUT,
        help="JSON output directory (default: $REUSE_OUT or src/out)",
    )
    parser.add_argument(
        "--no-write", action="store_true", help="print scores without writing JSON"
    )
    args = parser.parse_args()

    specs = read_projects()
    unknown = [project for project in args.projects if project not in specs]
    if unknown:
        parser.error(
            f"unknown project(s) {unknown}; available: {', '.join(specs)}"
        )

    had_error = False
    for project in args.projects:
        try:
            if args.prepare_inputs or args.refresh_inputs:
                prepare_inputs(project, args.refresh_inputs)
            universe, succ, direct, measure_path, internal_path = load_graph(
                project, args.setname, args.edges, specs
            )
            result = compute_metrics(
                universe, succ, direct, args.tau, args.max_paths
            )
            result = {
                "project": project,
                "set": args.setname,
                "edgePolicy": args.edges,
                "directEdgePolicy": (
                    "compiled term dependency, deduplicated per "
                    "(test problem, library declaration)"
                ),
                "sourceInputs": {
                    "measure": str(measure_path),
                    "internal": str(internal_path),
                },
                **result,
            }

            scores = result["scores"]
            print(f"{project} [{args.setname}; edges={args.edges}; tau={args.tau}]")
            print(
                "  "
                + "  ".join(
                    f"{name}={render_number(scores[name])}"
                    for name in ("TRD", "Hourglass", "DRE", "uD", "uT")
                )
            )
            inputs = result["inputs"]
            print(
                f"  |T|={inputs['testProblems']} |L|={inputs['libraryDeclarations']} "
                f"direct={inputs['directReusePairs']} "
                f"transitive={inputs['transitiveReusePairs']} "
                f"paths={inputs['testToLeafPaths']}"
            )

            if not args.no_write:
                args.output_dir.mkdir(parents=True, exist_ok=True)
                output = args.output_dir / (
                    f"{project}_reusability_metrics_{args.setname}.json"
                )
                output.write_text(json.dumps(result, indent=2) + "\n")
                print(f"  wrote {output}")
        except (MetricsError, subprocess.CalledProcessError, OSError, json.JSONDecodeError) as exc:
            print(f"{project}: error: {exc}", file=sys.stderr)
            had_error = True
    return 1 if had_error else 0


if __name__ == "__main__":
    raise SystemExit(main())
