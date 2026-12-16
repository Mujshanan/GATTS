#!/usr/bin/env python3
"""Generate Lean examples from the shared CBC JSON decision vectors."""
from __future__ import annotations

import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
VECTORS = ROOT / "conformance" / "cbc_decisions.json"
OUTPUT = ROOT / ".lake" / "CBCConformance.lean"

DECISIONS = {
    "PASS": "Decision.pass",
    "FAIL": "Decision.fail",
    "ABSTAIN": "Decision.abstain",
    "OUT_OF_ENVELOPE": "Decision.outOfEnvelope",
    "INVALID_EVIDENCE": "Decision.invalidEvidence",
}


def lean_bool(value: bool) -> str:
    return "true" if value else "false"


def main() -> None:
    data = json.loads(VECTORS.read_text(encoding="utf-8"))
    lines = [
        "/- Generated from conformance/cbc_decisions.json; do not edit by hand. -/",
        "import GATTS.ClaimSemantics",
        "open GATTS.Certification",
        "",
    ]
    for case in data["state_claims"]:
        states = ", ".join(lean_bool(value) for value in case["compatible_states"])
        expected = DECISIONS[case["expected"]]
        lines.extend([
            f"/-- CBC vector: {case['id']} -/",
            f"example : decideStateClaim [{states}] = {expected} := by rfl",
            "",
        ])
    for case in data["universal_guarantees"]:
        args = " ".join(
            lean_bool(case[key])
            for key in ("in_envelope", "proof_verified", "counterexample_verified")
        )
        expected = DECISIONS[case["expected"]]
        lines.extend([
            f"/-- CBC vector: {case['id']} -/",
            f"example : decideUniversalGuarantee {args} = {expected} := by rfl",
            "",
        ])
    OUTPUT.parent.mkdir(parents=True, exist_ok=True)
    OUTPUT.write_text("\n".join(lines), encoding="utf-8")


if __name__ == "__main__":
    main()
