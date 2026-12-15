#!/usr/bin/env bash
# Kernel check of BergerCapacity.lean with plain Lean 4.36.0 core (no Mathlib, no Lake).
# Usage: LEAN=/path/to/lean ./check.sh
set -euo pipefail
LEAN=${LEAN:-lean}
cd "$(dirname "$0")"
! grep -nE '\b(sorry|admit|axiom|native_decide)\b' BergerCapacity.lean
tmp=$(mktemp -d)
sed 's/^end BergerCapacity$//' BergerCapacity.lean > "$tmp/AxCheck.lean"
cat >> "$tmp/AxCheck.lean" <<'X'
end BergerCapacity
#print axioms BergerCapacity.capK_stable
#print axioms BergerCapacity.cap_antitone
#print axioms BergerCapacity.cap_round
#print axioms BergerCapacity.cap_collapse
#print axioms BergerCapacity.cap_sandwich
X
"$LEAN" "$tmp/AxCheck.lean"
