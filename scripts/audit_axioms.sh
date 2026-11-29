#!/usr/bin/env bash
# Source checks run by CI next to `lake build` (which replays the audit in
# LeanSpatialStatistics/Axioms.lean): no sorry, admit, project axiom,
# native_decide or escape hatch, and the library does not import the
# examples or the audit.
set -euo pipefail
cd "$(dirname "$0")/.."
fail=0
if grep -R -nE '\b(sorry|admit|native_decide)\b' LeanSpatialStatistics LeanSpatialStatistics.lean \
    | grep -v -- '--' ; then fail=1; fi
if grep -R -nE '^\s*((private|protected|noncomputable)\s+)*axiom\s' LeanSpatialStatistics LeanSpatialStatistics.lean; then
  fail=1
fi
if grep -R -nE '@\[extern|implemented_by|\bunsafe\b' LeanSpatialStatistics LeanSpatialStatistics.lean; then fail=1; fi
if grep -nE '^import .*(Examples|Axioms)' LeanSpatialStatistics.lean; then fail=1; fi
for f in $(find LeanSpatialStatistics -name '*.lean' ! -path '*/Examples/*' ! -name Axioms.lean); do
  m=$(echo "${f%.lean}" | tr / .)
  if ! grep -qx "import $m" LeanSpatialStatistics.lean; then echo "$m is not imported by LeanSpatialStatistics.lean"; fail=1; fi
done
exit $fail
