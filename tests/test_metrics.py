"""Tests: metric formulas on hand-computed graphs, naming policy, and the example end to end.

    python3 -m unittest discover tests
"""
from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from fractions import Fraction
from pathlib import Path

REPO = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(REPO / "src"))

import names  # noqa: E402
from reusability_metrics import compute_metrics  # noqa: E402


def graph(edges: dict[str, list[str]]) -> tuple[set, dict]:
    universe = set(edges) | {d for ds in edges.values() for d in ds}
    return universe, {n: tuple(sorted(edges.get(n, ()))) for n in universe}


class Formulas(unittest.TestCase):
    """Library a -> b -> {x, y, z}; problems P1 uses a, P2 and P3 use b."""

    def setUp(self):
        self.universe, self.succ = graph({"a": ["b"], "b": ["x", "y", "z"]})
        self.direct = {"P1": {"a"}, "P2": {"b"}, "P3": {"b"}}

    def test_scores(self):
        r = compute_metrics(self.universe, self.succ, self.direct, Fraction(9, 10), 10_000)
        s, i = r["scores"], r["inputs"]
        # k_v: a=1, b=3, x=y=z=3  ->  sum 13 over |T||L| = 3*5
        self.assertAlmostEqual(s["TRD"], 13 / 15)
        # d_v: a=1, b=2 over the 2 directly used declarations
        self.assertAlmostEqual(s["DRE"], 3 / 2)
        self.assertAlmostEqual(s["uD"], 40.0)    # {a, b} of 5
        self.assertAlmostEqual(s["uT"], 100.0)   # all 5 reached
        # 9 paths (P1: a-b-x/y/z, P2 and P3: b-x/y/z), target ceil(0.9*9) = 9:
        # C_G = 1 ({b} lies on every path), C_F = 3 (each leaf carries 3)
        self.assertEqual(i["testToLeafPaths"], 9)
        self.assertAlmostEqual(s["Hourglass"], 1 - 1 / 3)

    def test_hourglass_limit_keeps_other_metrics(self):
        r = compute_metrics(self.universe, self.succ, self.direct, Fraction(9, 10), max_paths=5)
        self.assertIsNone(r["scores"]["Hourglass"])
        self.assertIn("--max-paths", r["metricDetails"]["Hourglass"]["error"])
        self.assertAlmostEqual(r["scores"]["TRD"], 13 / 15)

    def test_unused_declaration_counts_in_denominator(self):
        universe, succ = graph({"a": ["b"], "b": [], "unused": []})
        r = compute_metrics(universe, succ, {"P1": {"a"}}, Fraction(9, 10), 100)
        self.assertAlmostEqual(r["scores"]["TRD"], 2 / 3)
        self.assertAlmostEqual(r["scores"]["uT"], 200 / 3)


class Naming(unittest.TestCase):
    def tearDown(self):
        names.set_authored(None)
        names.set_library(None)

    def test_generated_constants_fold_onto_parent(self):
        self.assertEqual(names.fold("Lib.foo._proof_1"), "Lib.foo")
        self.assertEqual(names.fold("Lib.foo.eq_1"), "Lib.foo")
        self.assertEqual(names.fold("Lib.S.mk"), "Lib.S")
        self.assertEqual(names.fold("_private.Lib.M.0.Lib.bar"), "Lib.bar")

    def test_authored_name_is_never_folded(self):
        self.assertEqual(names.fold("Lib.S.eq"), "Lib.S")            # spelling alone
        names.set_authored({"Lib.S.eq"})
        self.assertEqual(names.fold("Lib.S.eq"), "Lib.S.eq")
        self.assertEqual(names.fold("Lib.S.eq._proof_1"), "Lib.S.eq")

    def test_membership_by_module_not_namespace(self):
        self.assertTrue(names.in_ns("Lib.foo", "Lib"))
        self.assertFalse(names.in_ns("Nat.le_lib", "Lib"))
        names.set_library({"Lib.foo", "Nat.le_lib"})
        self.assertTrue(names.in_ns("Nat.le_lib", "Lib"))
        self.assertFalse(names.in_ns("Lib.not_compiled_here", "Lib"))


@unittest.skipUnless(shutil.which("lake"), "needs a Lean toolchain (elan/lake)")
class Example(unittest.TestCase):
    """The bundled example project, end to end; values computed by hand in README.md."""

    def test_example(self):
        if not (REPO / "example/.lake/build/lib/lean/Problems/P3.olean").is_file():
            subprocess.run(["lake", "build"], cwd=REPO / "example", check=True,
                           capture_output=True)
        with tempfile.TemporaryDirectory() as tmp:
            cfg = Path(tmp) / "config.json"
            subprocess.run([sys.executable, REPO / "make_config.py", "--config", cfg,
                            "--name", "example", "--root", REPO / "example",
                            "--library", "MyLib", "--problems", "Problems/*.lean"],
                           check=True, capture_output=True)
            subprocess.run([sys.executable, REPO / "run.py", cfg, "example",
                            "--out", Path(tmp) / "out"], check=True, capture_output=True,
                           env={**os.environ})
            r = json.loads((Path(tmp) / "out/example_reusability_metrics_test.json").read_text())
        s, i = r["scores"], r["inputs"]
        self.assertEqual((i["testProblems"], i["libraryDeclarations"]), (3, 6))
        self.assertAlmostEqual(s["TRD"], 8 / 18)
        self.assertAlmostEqual(s["DRE"], 6 / 4)
        self.assertAlmostEqual(s["uD"], 400 / 6)
        self.assertAlmostEqual(s["uT"], 500 / 6)
        self.assertEqual(s["Hourglass"], 0.0)


if __name__ == "__main__":
    unittest.main()
