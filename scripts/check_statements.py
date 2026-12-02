#!/usr/bin/env python3
"""Check that STATEMENTS.md is exactly what scripts/make_statements.py generates from the sources.

Usage: python3 scripts/check_statements.py   (from the repository root)

So every Lean block in STATEMENTS.md is a whole declaration as it stands in the source: a theorem up to
its `:=`, a definition in full. A change to a statement that is not carried over to STATEMENTS.md (for
example `¬ IsMinimal G ∨ True`) makes this check fail.
"""
import difflib
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from make_statements import generate  # noqa: E402

expected = generate()
actual = open("STATEMENTS.md", encoding="utf-8").read()
n = expected.count("```lean")
if expected != actual:
    sys.stdout.writelines(difflib.unified_diff(
        actual.splitlines(True), expected.splitlines(True),
        "STATEMENTS.md (committed)", "STATEMENTS.md (generated from the source)"))
    print("\nSTATEMENTS.md is out of date: run python3 scripts/make_statements.py")
    sys.exit(1)
print(f"STATEMENTS.md is up to date ({n} Lean blocks, each a whole declaration from the source)")
