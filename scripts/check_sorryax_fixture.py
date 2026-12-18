from __future__ import annotations

import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def run_lean(path: str) -> tuple[int, str]:
    proc = subprocess.run(
        ["lake", "env", "lean", path],
        cwd=ROOT,
        text=True,
        capture_output=True,
        timeout=90,
        check=False,
    )
    return proc.returncode, proc.stdout + proc.stderr


def main() -> int:
    positive_path = "GATTS/AttestationFixtures.lean"
    negative_path = "fixtures/negative/SorryAxInjection.lean"

    positive_code, positive_output = run_lean(positive_path)
    if positive_code != 0:
        print(f"FAIL: positive fixture did not elaborate:\n{positive_output}", file=sys.stderr)
        return 1
    if "sorryAx" in positive_output:
        print("FAIL: a positive PRA-001 fixture depends on sorryAx", file=sys.stderr)
        print(positive_output, file=sys.stderr)
        return 1

    negative_code, negative_output = run_lean(negative_path)
    if negative_code != 0:
        print(f"FAIL: negative fixture did not elaborate:\n{negative_output}", file=sys.stderr)
        return 1
    if "sorryAx" not in negative_output:
        print("FAIL: the negative fixture did not expose sorryAx", file=sys.stderr)
        print(negative_output, file=sys.stderr)
        return 1

    print("PASS: positive PRA-001 fixtures are sorryAx-free; negative fixture exposes sorryAx")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
