#!/usr/bin/env python3
"""Append `#print axioms` checks pinned to the three standard axioms to
LeanSpatialStatistics/Axioms.lean, for the given names (without the
`SpatialStatistics.` prefix)."""
import sys
path = "LeanSpatialStatistics/Axioms.lean"
s = open(path).read()
for n in sys.argv[1:]:
    full = n if n.startswith("SpatialStatistics.") else "SpatialStatistics." + n
    if f"#print axioms {full}\n" in s:
        continue
    s += (f"\n/-- info: '{full}' depends on axioms: [propext, Classical.choice, Quot.sound] -/\n"
          f"#guard_msgs (whitespace := lax) in\n#print axioms {full}\n")
open(path, "w").write(s)
