# ruff: noqa: RUF001
"""Acceptance-policy cases for the Lean build warnings and the whole-library axiom audit."""

import json
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from check_lean import (
    AUDIT_BEGIN,
    AUDIT_END,
    LEAN_ROOT,
    STANDARD_AXIOMS,
    load_policy,
    parse_audit,
    validate_audit,
    validate_build,
)

HARD = "Posture/EqualVolume/HardVolumes.lean"
SORRY = "warning: {file}:{line}:8: declaration uses `sorry`"
STANDARD = set(STANDARD_AXIOMS)


def declaration(name, axioms, kind="theorem", internal=False):
    return {"name": name, "kind": kind, "internal": internal, "axioms": list(axioms)}


def audit(*declarations):
    return {"root": "Posture", "modules": 2, "declarations": list(declarations)}


class BuildPolicyTests(unittest.TestCase):
    def test_accepts_exactly_the_deferred_sorry_warnings(self):
        output = "\n".join(
            [
                "⚠ [9/10] Replayed Posture.EqualVolume.HardVolumes",
                SORRY.format(file=HARD, line=34),
                SORRY.format(file=HARD, line=46),
                "Build completed successfully (10 jobs).",
            ]
        )
        validate_build(output, [HARD, HARD])
        validate_build("Build completed successfully (10 jobs).", [])

    def test_rejects_a_new_sorry_and_a_stale_deferred_entry(self):
        one = SORRY.format(file=HARD, line=34)
        elsewhere = SORRY.format(file="Posture/Laguerre/Dual.lean", line=7)
        for output, deferred in [
            (one + "\n" + elsewhere, [HARD]),  # an undeclared sorry in another file
            (one + "\n" + one, [HARD]),  # a second sorry in the same file
            (one, [HARD, HARD]),  # one deferred proof has landed; the list is stale
            ("", [HARD]),
        ]:
            with self.subTest(output=output), self.assertRaises(ValueError):
                validate_build(output, deferred)

    def test_rejects_every_other_warning(self):
        for warning in [
            "warning: Posture/A.lean:79:12: `Foo.bar` has been deprecated: Use `Foo.baz`",
            "warning: Posture/A.lean:26:100: This line exceeds the 100 character limit",
            "warning: Posture/A.lean: imports `Mathlib.X` from package `mathlib`, which is "
            "designed for use with the module system",
        ]:
            with self.subTest(warning=warning), self.assertRaisesRegex(ValueError, "other than"):
                validate_build(warning, [])

    def test_recognises_the_quote_styles_lean_has_used(self):
        for quoted in ["`sorry`", "'sorry'", "‘sorry’"]:
            validate_build(f"warning: {HARD}:34:8: declaration uses {quoted}", [HARD])


class AxiomPolicyTests(unittest.TestCase):
    def test_accepts_standard_subsets_and_deferred_sorry(self):
        summary = validate_audit(
            audit(
                declaration("Posture.a", []),
                declaration("Posture.b", ["propext", "Quot.sound"]),
                declaration("Posture.c._proof_1", sorted(STANDARD), internal=True),
                declaration("Posture.hard", ["propext", "sorryAx"]),
            ),
            STANDARD,
            {"Posture.hard"},
        )
        self.assertEqual(summary["audited"], 4)
        self.assertEqual(summary["named_theorems"], 3)
        self.assertEqual(summary["deferred"], ["Posture.hard"])
        self.assertIn("sorryAx", summary["axioms_used"])

    def test_rejects_sorry_custom_and_compiler_axioms_outside_the_deferred_list(self):
        for axiom in ["sorryAx", "Posture.fake", "Lean.ofReduceBool", "Lean.trustCompiler"]:
            with self.subTest(axiom=axiom), self.assertRaisesRegex(ValueError, "forbidden"):
                validate_audit(audit(declaration("Posture.a", [axiom])), STANDARD, set())

    def test_rejects_a_proof_resting_on_a_deferred_lemma(self):
        report = audit(
            declaration("Posture.hard", ["sorryAx"]),
            declaration("Posture.consequence", ["propext", "sorryAx"]),
        )
        with self.assertRaisesRegex(ValueError, "consequence uses forbidden"):
            validate_audit(report, STANDARD, {"Posture.hard"})

    def test_deferred_entries_are_checked_in_both_directions(self):
        proved = audit(declaration("Posture.hard", ["propext"]))
        with self.assertRaisesRegex(ValueError, "no longer depends on sorryAx"):
            validate_audit(proved, STANDARD, {"Posture.hard"})
        extra = audit(declaration("Posture.hard", ["sorryAx", "Posture.fake"]))
        with self.assertRaisesRegex(ValueError, "forbidden"):
            validate_audit(extra, STANDARD, {"Posture.hard"})
        renamed = audit(declaration("Posture.a", []))
        with self.assertRaisesRegex(ValueError, "not found"):
            validate_audit(renamed, STANDARD, {"Posture.hard"})

    def test_rejects_empty_misrooted_and_duplicated_audits(self):
        entry = declaration("Posture.a", [])
        for report in [
            audit(),
            {"root": "Mathlib", "declarations": [entry]},
            audit(entry, entry),
        ]:
            with self.subTest(report=report), self.assertRaises(ValueError):
                validate_audit(report, STANDARD, set())

    def test_cannot_expand_policy_to_custom_axioms(self):
        with self.assertRaisesRegex(ValueError, "Nonstandard permitted"):
            validate_audit(audit(declaration("Posture.a", ["fake"])), STANDARD | {"fake"}, set())
        with self.assertRaisesRegex(ValueError, "Nonstandard permitted"):
            validate_audit(audit(declaration("Posture.a", [])), {"sorryAx"}, set())

    def test_report_is_read_only_between_its_markers(self):
        report = audit(declaration("Posture.a", []))
        output = "\n".join(["noise", AUDIT_BEGIN, json.dumps(report), AUDIT_END])
        self.assertEqual(parse_audit(output), report)
        for broken in ["", AUDIT_BEGIN + "\n{}", output + "\n" + output]:
            with self.subTest(broken=broken), self.assertRaises(ValueError):
                parse_audit(broken)


class RepositoryPolicyTests(unittest.TestCase):
    def test_policy_files_are_consistent_with_the_sources(self):
        permitted, deferred = load_policy()
        self.assertLessEqual(permitted, STANDARD)
        for name, file in deferred.items():
            source = LEAN_ROOT / file
            self.assertTrue(source.is_file(), file)
            self.assertTrue(name.startswith("Posture."), name)
            self.assertIn(f"theorem {name.rsplit('.', 1)[1]} ", source.read_text(), name)

    def test_contract_names_only_stated_theorems_and_no_definition_holes(self):
        config = json.loads((LEAN_ROOT / "comparator.json").read_text())
        challenge = (LEAN_ROOT / "Verification" / "Challenge.lean").read_text()
        self.assertEqual(config["challenge_module"], "Verification.Challenge")
        self.assertEqual(config["solution_module"], "Posture")
        self.assertEqual(config["definition_names"], [])
        self.assertTrue(config["theorem_names"])
        self.assertEqual(len(config["theorem_names"]), len(set(config["theorem_names"])))
        for name in config["theorem_names"]:
            self.assertIn(f"theorem {name.rsplit('.', 1)[1]} ", challenge, name)
        imports = [line for line in challenge.splitlines() if line.startswith("import ")]
        self.assertTrue(imports)
        self.assertFalse([line for line in imports if "Posture" in line])

    def test_deferred_declarations_are_outside_the_contract(self):
        config = json.loads((LEAN_ROOT / "comparator.json").read_text())
        _, deferred = load_policy()
        self.assertFalse(set(config["theorem_names"]) & set(deferred))


if __name__ == "__main__":
    unittest.main()
