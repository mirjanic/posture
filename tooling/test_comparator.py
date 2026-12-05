#!/usr/bin/env python3
"""Run real sandboxed Comparator acceptance and rejection controls in a temporary Lean project.

These exercise the actual ``lake comparator`` of the toolchain pinned in ``lean/lean-toolchain``
on tiny Mathlib-free projects: one closed proof that must be accepted, and three validly
elaborated alternatives that must be rejected (a changed statement, a changed definition behind
an unchanged statement, and an unapproved axiom). They need ``bwrap``.
"""

import json
import subprocess
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LEAN_ROOT = ROOT / "lean"
PERMITTED = ["propext", "Classical.choice", "Quot.sound"]


class ComparatorControls(unittest.TestCase):
    def compare(self, challenge: str, solution: str) -> subprocess.CompletedProcess:
        with tempfile.TemporaryDirectory(prefix="mm-comparator-control-") as directory:
            project = Path(directory)
            (project / "lean-toolchain").write_text((LEAN_ROOT / "lean-toolchain").read_text())
            (project / "lakefile.toml").write_text(
                'name = "ComparatorControl"\nversion = "0.1.0"\n'
                '[[lean_lib]]\nname = "Challenge"\n[[lean_lib]]\nname = "Solution"\n'
            )
            (project / "Challenge.lean").write_text(challenge)
            (project / "Solution.lean").write_text(solution)
            (project / "comparator.json").write_text(
                json.dumps(
                    {
                        "challenge_module": "Challenge",
                        "solution_module": "Solution",
                        "theorem_names": ["headline"],
                        "permitted_axioms": PERMITTED,
                    }
                )
            )
            manifest = subprocess.run(
                ["lake", "update"], cwd=project, text=True, capture_output=True
            )
            self.assertEqual(manifest.returncode, 0, manifest.stdout + manifest.stderr)
            return subprocess.run(
                ["lake", "comparator"], cwd=project, text=True, capture_output=True
            )

    def test_accepts_closed_proof(self):
        run = self.compare(
            "theorem headline : True := by sorry\n", "theorem headline : True := by trivial\n"
        )
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)

    def test_rejects_changed_statement(self):
        run = self.compare(
            "theorem headline : True := by sorry\n", "theorem headline : 1 = 1 := rfl\n"
        )
        self.assertEqual(run.returncode, 1, run.stdout + run.stderr)
        self.assertIn("statement do not match", run.stderr)

    def test_rejects_unapproved_axiom(self):
        run = self.compare(
            "theorem headline : True := by sorry\n",
            "axiom fake : True\ntheorem headline : True := fake\n",
        )
        self.assertEqual(run.returncode, 1, run.stdout + run.stderr)
        self.assertIn("Illegal axiom detected", run.stderr)

    def test_rejects_changed_definition_behind_same_statement(self):
        run = self.compare(
            "def degree : Nat := 1\ntheorem headline : degree = degree := by sorry\n",
            "def degree : Nat := 0\ntheorem headline : degree = degree := rfl\n",
        )
        self.assertEqual(run.returncode, 1, run.stdout + run.stderr)
        self.assertIn("Const does not match", run.stderr)

    def test_rejects_proof_resting_on_sorry(self):
        run = self.compare(
            "theorem headline : True := by sorry\n",
            "theorem deferred : True := by sorry\ntheorem headline : True := deferred\n",
        )
        self.assertEqual(run.returncode, 1, run.stdout + run.stderr)
        self.assertIn("Illegal axiom detected", run.stderr)


if __name__ == "__main__":
    unittest.main()
