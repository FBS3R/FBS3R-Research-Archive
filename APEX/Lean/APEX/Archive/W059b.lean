import APEX.Archive.W059

/-!
# FBS3R-W059#2: the fibre no-go under the geometric reading of "bounded"

`APEX.Archive.W059` refutes the fibre-forcing no-go for the literal hypothesis `sup |μ| < ∞`
(constant `μ > 12` is coercive at round configurations). Under the geometric reading
`|h|_g = |μ|/z ≤ M`, the no-go holds: at every round configuration (`z = x`) the fibre
contribution to `∂_τ K_B` is bounded below by the quadratic term `-(2M/3)·K_B`, so it cannot
supply a cubic `-γ K_B^{3/2}` term for large curvature. (Lemma found by the round-7 audit.)
-/

namespace APEX.Archive.W059b

theorem fibre_geometric_bound (x μ M : ℝ) (hx : 0 < x) (hμ : |μ| ≤ M * x) :
    -(2 * M / 3) * APEX.Archive.W059.KB x x ≤ APEX.Archive.W059.dKB x x 0 μ := by
  rw [APEX.Archive.W059.fibre_contribution x x μ hx.ne', APEX.Archive.W059.KB_round x hx.ne']
  have h1 : μ ≤ M * x := le_trans (le_abs_self μ) hμ
  have hx3 : 0 < x ^ 3 := by positivity
  rw [show μ * 8 * (11 * x - 12 * x) / x ^ 4 = -(8 * μ) / x ^ 3 by field_simp; ring,
      show -(2 * M / 3) * (12 / x ^ 2) = -(8 * (M * x)) / x ^ 3 by field_simp; ring]
  apply div_le_div_of_nonneg_right _ hx3.le
  linarith

end APEX.Archive.W059b

