#!/usr/bin/env python3
# ruff: noqa: RUF001
"""Acceptance checks for the Lean library in lean/: build, warning policy, axiom audit.

The policy has two inputs. ``lean/comparator.json`` names the permitted axioms, a subset of
``propext``, ``Classical.choice`` and ``Quot.sound``. ``lean/deferred.json`` names the
declarations that are stated but not yet proved. The checks are strict in both directions:

* the build may warn only about ``sorry``, exactly once per deferred declaration;
* every declaration of every ``Posture.*`` module is audited, including auxiliary ones;
* a deferred declaration must depend on ``sorryAx``, and nothing else may.

So a new ``sorry``, a custom ``axiom``, a ``native_decide``, a declaration that silently builds
on a deferred one, and a deferred entry whose proof has landed are all reported.
"""

from __future__ import annotations

import argparse
import collections
import json
import re
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LEAN_ROOT = ROOT / "lean"
VERIFICATION = LEAN_ROOT / ".lake" / "verification"
STANDARD_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
SORRY_AXIOM = "sorryAx"
AUDIT_ROOT = "Posture"
AUDIT_BEGIN, AUDIT_END = "MM-AXIOM-AUDIT-BEGIN", "MM-AXIOM-AUDIT-END"
WARNING = re.compile(r"^warning: (?P<rest>.*)$", re.MULTILINE)
SORRY_WARNING = re.compile(r"^(?P<file>\S+?):\d+:\d+: declaration uses [`'‘]sorry[`'’]$")


def load_policy(lean_root: Path = LEAN_ROOT) -> tuple[set[str], dict[str, str]]:
    """Return the permitted axioms and a map from each deferred declaration to its file."""
    permitted = set(json.loads((lean_root / "comparator.json").read_text())["permitted_axioms"])
    entries = json.loads((lean_root / "deferred.json").read_text())["deferred"]
    deferred = {entry["declaration"]: entry["file"] for entry in entries}
    if len(deferred) != len(entries):
        raise ValueError("deferred.json lists a declaration twice")
    return permitted, deferred


def validate_build(output: str, deferred_files: list[str]) -> None:
    """Accept only ``sorry`` warnings, exactly one per deferred declaration in its file."""
    sorry_files = []
    other = []
    for match in WARNING.finditer(output):
        sorry = SORRY_WARNING.match(match["rest"].strip())
        if sorry:
            sorry_files.append(sorry["file"])
        else:
            other.append(match[0].strip())
    if other:
        raise ValueError(
            "The build reports warnings other than deferred proofs:\n" + "\n".join(other)
        )
    found, expected = collections.Counter(sorry_files), collections.Counter(deferred_files)
    if found != expected:
        raise ValueError(
            f"`sorry` warnings do not match deferred.json: build reports {dict(found)}, "
            f"policy expects {dict(expected)}"
        )


def parse_audit(output: str) -> dict:
    """Extract the JSON report printed by ``lean/tooling/AxiomAudit.lean``."""
    lines = output.splitlines()
    if lines.count(AUDIT_BEGIN) != 1 or lines.count(AUDIT_END) != 1:
        raise ValueError("The axiom audit did not print exactly one report")
    begin, end = lines.index(AUDIT_BEGIN), lines.index(AUDIT_END)
    if end != begin + 2:
        raise ValueError("The axiom audit report is malformed")
    return json.loads(lines[begin + 1])


def validate_audit(report: dict, permitted: set[str], deferred: set[str]) -> dict:
    """Check every audited declaration against the policy and return a summary.

    A deferred declaration must use ``sorryAx`` and otherwise only permitted axioms. Every other
    declaration must use only permitted axioms. Each deferred name must occur in the report.
    """
    if not permitted <= STANDARD_AXIOMS:
        raise ValueError(f"Nonstandard permitted axioms: {sorted(permitted - STANDARD_AXIOMS)}")
    declarations = report.get("declarations") or []
    if report.get("root") != AUDIT_ROOT or not declarations:
        raise ValueError("The audit covers no declarations of the Posture library")
    names = [entry["name"] for entry in declarations]
    if len(names) != len(set(names)):
        raise ValueError("The audit lists a declaration twice")
    missing = sorted(deferred - set(names))
    if missing:
        raise ValueError(f"Deferred declarations not found in the library: {missing}")
    problems = []
    used: set[str] = set()
    for entry in declarations:
        axioms = set(entry["axioms"])
        used |= axioms
        illegal = axioms - permitted
        if entry["name"] in deferred:
            if SORRY_AXIOM not in axioms:
                problems.append(
                    f"{entry['name']} is listed as deferred but no longer depends on sorryAx; "
                    "remove it from lean/deferred.json and update lean/README.md"
                )
            elif illegal != {SORRY_AXIOM}:
                problems.append(f"{entry['name']} uses forbidden axioms: {sorted(illegal)}")
        elif illegal:
            problems.append(f"{entry['name']} uses forbidden axioms: {sorted(illegal)}")
    if problems:
        raise ValueError("\n".join(problems))
    kinds = collections.Counter(entry["kind"] for entry in declarations)
    return {
        "root": report["root"],
        "modules": report.get("modules"),
        "audited": len(declarations),
        "by_kind": dict(sorted(kinds.items())),
        "named_theorems": sum(
            1 for e in declarations if e["kind"] == "theorem" and not e.get("internal")
        ),
        "permitted_axioms": sorted(permitted),
        "axioms_used": sorted(used),
        "deferred": sorted(deferred),
    }


def run(command: list[str]) -> subprocess.CompletedProcess:
    return subprocess.run(
        command, cwd=LEAN_ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT
    )


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--build", action="store_true", help="also build the library and apply the warning policy"
    )
    args = parser.parse_args()
    VERIFICATION.mkdir(parents=True, exist_ok=True)
    report_path = VERIFICATION / "axioms.json"
    report_path.unlink(missing_ok=True)
    try:
        permitted, deferred = load_policy()
    except (OSError, KeyError, ValueError) as error:
        print(f"Lean policy files are unreadable: {error}", file=sys.stderr)
        return 1
    if args.build:
        build = run(["lake", "build"])
        print(build.stdout, end="")
        if build.returncode:
            return build.returncode
        try:
            validate_build(build.stdout, list(deferred.values()))
        except ValueError as error:
            print(f"Lean build policy failed: {error}", file=sys.stderr)
            return 1
        sanity = run(["lake", "build", "Sanity"])
        if sanity.returncode:
            print(sanity.stdout, end="")
            print(
                "The Sanity target (site counts against eq:Ncount and posture) failed.",
                file=sys.stderr,
            )
            return sanity.returncode
        print("Lean build passed: only the deferred `sorry` warnings; Sanity checks hold.")
    audit = run(["lake", "env", "lean", "tooling/AxiomAudit.lean"])
    if audit.returncode:
        print(audit.stdout, end="")
        return audit.returncode
    try:
        summary = validate_audit(parse_audit(audit.stdout), permitted, set(deferred))
    except (ValueError, KeyError, json.JSONDecodeError) as error:
        print(f"Axiom audit failed: {error}", file=sys.stderr)
        return 1
    report_path.write_text(json.dumps(summary, indent=2) + "\n")
    print(
        f"Axiom audit passed: {summary['audited']} declarations in {summary['modules']} modules "
        f"use only permitted axioms, except the {len(deferred)} deferred in lean/deferred.json."
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
