import Mathlib
set_option autoImplicit false
namespace APEX.Family381.ChargeGap

/-- Scalar consequences of the defect identity; no geometric premise is asserted here. -/
theorem charge_gap (C S A B M T U : ℝ) (d : ℕ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hM : 0 ≤ M) (hT : 0 ≤ T) (hU : 0 ≤ U)
    (hid : 3/32*S - 12*C = 4*C*(d : ℝ) + A + B/2 + M + T/8 + U/24) :
    128*C + (128/3)*C*(d : ℝ) ≤ S := by
  nlinarith [hid]

theorem charge_isolation (C S A B M T U : ℝ) (d : ℕ)
    (hC : 0 < C) (hA : 0 ≤ A) (hB : 0 ≤ B) (hM : 0 ≤ M) (hT : 0 ≤ T) (hU : 0 ≤ U)
    (hid : 3/32*S - 12*C = 4*C*(d : ℝ) + A + B/2 + M + T/8 + U/24)
    (hS : S < (512/3)*C) : d = 0 := by
  by_contra hn
  have hnat : 1 ≤ d := by omega
  have hd : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hnat
  have hc : 0 ≤ 4*C := by linarith
  have hp := mul_le_mul_of_nonneg_left hd hc
  nlinarith [hid, hp]

theorem defect_controls (C S eps A B M T U : ℝ) (d : ℕ)
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hB : 0 ≤ B) (hM : 0 ≤ M) (hT : 0 ≤ T) (hU : 0 ≤ U)
    (hid : 3/32*S - 12*C = 4*C*(d : ℝ) + A + B/2 + M + T/8 + U/24)
    (hS : S ≤ 128*C + eps) :
    4*C*(d : ℝ) ≤ 3*eps/32 ∧ A ≤ 3*eps/32 ∧ B ≤ 3*eps/16 ∧
      M ≤ 3*eps/32 ∧ T ≤ 3*eps/4 ∧ U ≤ 9*eps/4 := by
  have hp : 0 ≤ 4*C*(d : ℝ) := by positivity
  exact ⟨by linarith [hid, hS], by linarith [hid, hS, hp],
    by linarith [hid, hS, hp], by linarith [hid, hS, hp],
    by linarith [hid, hS, hp], by linarith [hid, hS, hp]⟩

#print axioms charge_gap
#print axioms charge_isolation
#print axioms defect_controls
end APEX.Family381.ChargeGap
