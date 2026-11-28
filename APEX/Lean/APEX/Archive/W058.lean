import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# FBS3R-W058 (2026-06-26, *Expanding Hopf-Lifted Ricci-Type Flows and Planck-Boundary Curvature
Control in Compact S³ Sectors*)

Audit claim `FBS3R-W058#2` (status OPEN). Original audit text:
«Форсинг только по слою меняет знак при u = (c/a)² = 12/11.»
Paper: Berger metrics `a²(σ₁²+σ₂²) + c²σ₃²`, `x = a²`, `z = c²`, `u = z/x`; Ricci eigenvalues
`r₁ = r₂ = 2(2−u)/x`, `r₃ = 2u/x` (31); `K_B(x,u) = |Rm|² = 4(16 − 24u + 11u²)/x²` (35).
Fibre-restoring forcing `h_fib = μ σ₃⊗σ₃`: `ẋ|fib = 0`, `ż|fib = μ`, and
`dK_B/dτ|fib = μ · 8(11u − 12)/x³` (53); *for positive `μ` this term is negative only when
`u < 12/11`.*

## Proved
* `KB_eq_rm`: with `r₁, r₃` of (31) (written in `x, z`), `4|Ric|² − R² = K_B(x,z)
  = 4(16x² − 24xz + 11z²)/x⁴` (consistency of (35) with (31); same identity as FBS3R B37).
* `fibre_forcing_deriv`: along any curve with `ẋ = 0`, `ż = μ`, `x ≠ 0`,
  `d/dτ K_B = μ · 8 (11u − 12)/x³` (eq. 53), `u = z/x`.
* `fibre_forcing_sign`: for `μ > 0`, `x > 0`: this derivative is `< 0 ↔ u < 12/11`, `= 0 ↔
  u = 12/11`, `> 0 ↔ u > 12/11`.
-/

namespace APEX.Archive.W058

/-- Ricci eigenvalues (31) in `x = a²`, `z = c²`. -/
noncomputable def r1 (x z : ℝ) : ℝ := 2 * (2 * x - z) / x ^ 2
noncomputable def r3 (x z : ℝ) : ℝ := 2 * z / x ^ 2

/-- `K_B = |Rm|²` of eq. (35). -/
noncomputable def KB (x z : ℝ) : ℝ := 4 * (16 * x ^ 2 - 24 * x * z + 11 * z ^ 2) / x ^ 4

theorem KB_eq_rm (x z : ℝ) (hx : x ≠ 0) :
    4 * (2 * r1 x z ^ 2 + r3 x z ^ 2) - (2 * r1 x z + r3 x z) ^ 2 = KB x z := by
  unfold r1 r3 KB; field_simp; ring

theorem KB_u (x z : ℝ) (hx : x ≠ 0) : KB x z = 4 * (16 - 24 * (z / x) + 11 * (z / x) ^ 2) / x ^ 2 := by
  unfold KB; field_simp

/-- **Eq. (53) of W058.** -/
theorem fibre_forcing_deriv (X Z : ℝ → ℝ) (μ τ : ℝ) (hx : X τ ≠ 0)
    (hX : HasDerivAt X 0 τ) (hZ : HasDerivAt Z μ τ) :
    HasDerivAt (fun s => KB (X s) (Z s)) (μ * 8 * (11 * (Z τ / X τ) - 12) / X τ ^ 3) τ := by
  have hn : HasDerivAt (fun s => 4 * (16 * X s ^ 2 - 24 * X s * Z s + 11 * Z s ^ 2))
      (4 * (16 * (2 * X τ * 0) - 24 * (0 * Z τ + X τ * μ) + 11 * (2 * Z τ * μ))) τ := by
    have h1 := (hX.fun_pow 2)
    have h2 := hX.fun_mul hZ
    have h3 := hZ.fun_pow 2
    have := (((h1.const_mul 16).sub (h2.const_mul 24)).add (h3.const_mul 11)).const_mul 4
    convert this using 1
    · funext s; simp only [Pi.add_apply, Pi.sub_apply]; ring
    · norm_num
  have hd : HasDerivAt (fun s => X s ^ 4) (4 * X τ ^ 3 * 0) τ := by
    simpa using hX.fun_pow 4
  have := hn.div hd (pow_ne_zero 4 hx)
  unfold KB
  convert this using 1
  field_simp
  ring

theorem fibre_forcing_sign (x z μ : ℝ) (hx : 0 < x) (hμ : 0 < μ) :
    (μ * 8 * (11 * (z / x) - 12) / x ^ 3 < 0 ↔ z / x < 12 / 11) ∧
    (μ * 8 * (11 * (z / x) - 12) / x ^ 3 = 0 ↔ z / x = 12 / 11) ∧
    (0 < μ * 8 * (11 * (z / x) - 12) / x ^ 3 ↔ 12 / 11 < z / x) := by
  have hx3 : 0 < x ^ 3 := by positivity
  have hc : 0 < μ * 8 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [div_neg_iff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · linarith
      · have := (mul_neg_iff.mp h1); rcases this with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith
    · intro h; right; exact ⟨mul_neg_of_pos_of_neg hc (by linarith), hx3⟩
  · rw [div_eq_zero_iff, mul_eq_zero]
    constructor
    · rintro ((h | h) | h)
      · linarith
      · linarith
      · linarith
    · intro h; left; right; linarith
  · rw [div_pos_iff]
    constructor
    · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
      · have := (pos_and_pos_or_neg_and_neg_of_mul_pos h1); rcases this with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith
      · linarith
    · intro h; left; exact ⟨mul_pos hc (by linarith), hx3⟩

end APEX.Archive.W058

