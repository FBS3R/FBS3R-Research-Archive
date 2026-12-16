#!/usr/bin/env bash
# Kernel check of BergerCapacity.lean with plain Lean 4.36.0 core (no Mathlib, no Lake).
# Usage: LEAN=/path/to/lean ./check.sh
set -euo pipefail
LEAN=${LEAN:-lean}
cd "$(dirname "$0")"
! grep -nE '\b(sorry|admit|axiom|native_decide)\b' BergerCapacity.lean FockBekenstein.lean
tmp=$(mktemp -d)
sed 's/^end BergerCapacity$//' BergerCapacity.lean > "$tmp/AxCheck.lean"
cat >> "$tmp/AxCheck.lean" <<'X'
end BergerCapacity
#print axioms BergerCapacity.capK_stable
#print axioms BergerCapacity.cap_antitone
#print axioms BergerCapacity.cap_round
#print axioms BergerCapacity.cap_collapse
#print axioms BergerCapacity.cap_sandwich
#print axioms BergerCapacity.cap_collapse_iff
X
"$LEAN" "$tmp/AxCheck.lean"
sed 's/^end FockBekenstein$//' FockBekenstein.lean > "$tmp/Ax2.lean"
cat >> "$tmp/Ax2.lean" <<'X'
end FockBekenstein
#print axioms FockBekenstein.fock_conformal_le
#print axioms FockBekenstein.bits_le_twice_energy
#print axioms FockBekenstein.fock_sharp
#print axioms FockBekenstein.fock_four
#print axioms FockBekenstein.fock_universal
#print axioms FockBekenstein.fock_lower
#print axioms FockBekenstein.fock_gf
#print axioms FockBekenstein.length_vecs
#print axioms FockBekenstein.mem_vecs
#print axioms FockBekenstein.nodup_vecs
#print axioms FockBekenstein.fock_swap
#print axioms FockBekenstein.fock_dominated
#print axioms FockBekenstein.class_dominated
#print axioms FockBekenstein.sharp_generic
#print axioms FockBekenstein.conformal_scalar_end_to_end
#print axioms FockBekenstein.maxwell_bound
#print axioms FockBekenstein.dirac_bound
#print axioms FockBekenstein.fockF_le_fock
#print axioms FockBekenstein.kappa_1
#print axioms FockBekenstein.kappa_2
#print axioms FockBekenstein.kappa_3
#print axioms FockBekenstein.kappa_4
#print axioms FockBekenstein.kappa_5
#print axioms FockBekenstein.kappa_6
#print axioms FockBekenstein.kappa_7
#print axioms FockBekenstein.kappa_8
#print axioms FockBekenstein.kappa_9
#print axioms FockBekenstein.fock_energy
#print axioms FockBekenstein.fock_class_le
#print axioms FockBekenstein.kappa_ge7
#print axioms FockBekenstein.maxwell_sharp
#print axioms FockBekenstein.maxwell_six
#print axioms FockBekenstein.maxwell_end_to_end
#print axioms FockBekenstein.dirac_pow
#print axioms FockBekenstein.dirac_sharp
#print axioms FockBekenstein.dirac_three
#print axioms FockBekenstein.dirac_end_to_end
#print axioms FockBekenstein.qed_pow
#print axioms FockBekenstein.qed_sharp
#print axioms FockBekenstein.qed_eight_all
#print axioms FockBekenstein.qed_end_to_end
#print axioms FockBekenstein.fockQ_sum
X
"$LEAN" "$tmp/Ax2.lean"
