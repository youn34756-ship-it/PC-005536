#!/usr/bin/env python3
"""Check the registered statement and definitions against the supplied task.

The expected digest is SHA256 of the official Challenge.lean after removing
comments and folding whitespace. Only the proof body is replaced by the
official placeholder for this comparison; the submitted proof is untouched.
This is a source check, not a Lean comparator verdict.
"""
import hashlib
import re
import sys
from pathlib import Path

EXPECTED = "7b339fb1bded6ba5b3b66e3161d24662fe08a4a24afcdb9fcb1688c105d434d7"
START = "namespace PC005536\n"
TARGET = "theorem vonNeumann_crossover_sublogarithmic :"
PREFIX = "import Mathlib\nopen scoped BigOperators Matrix Matrix.Norms.L2Operator\nnoncomputable section\n"

def normalized(source):
    source = re.sub(r"/-[\s\S]*?-/", " ", source)
    source = re.sub(r"--[^\n]*", " ", source)
    return re.sub(r"\s+", " ", source).strip()

def main():
    path = Path(sys.argv[1] if len(sys.argv) > 1 else "lean/ScalarCrossover.lean")
    source = path.read_text(encoding="utf-8")
    start = source.index(START)
    target = source.index(TARGET, start)
    proof = source.index(":= by", target)
    scope_end = source.index("\nend PC005536", start)
    if scope_end < target:
        theorem_start = source.rindex("set_option maxHeartbeats 1000000 in", scope_end, target)
        recovered = PREFIX + source[start:scope_end] + "\n\n" + source[theorem_start:proof + len(":= by")] + "\n  exact sorry\n\nend PC005536\n"
    else:
        recovered = PREFIX + source[start:proof + len(":= by")] + "\n  exact sorry\n\nend PC005536\n"
    digest = hashlib.sha256(normalized(recovered).encode("utf-8")).hexdigest()
    if digest != EXPECTED:
        raise SystemExit(f"Registered source mismatch: {digest} != {EXPECTED}")
    print("Registered definition and target source fingerprint matches the uploaded task.")
    if len(sys.argv) > 2:
        Path(sys.argv[2]).write_text(recovered, encoding="utf-8")

if __name__ == "__main__":
    main()
