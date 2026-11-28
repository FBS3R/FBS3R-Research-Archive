import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# FBS3R-W081 (2026-09-05, *Pregeometric Relational Dynamics and Universal Causal Structure*)

Audit claims `FBS3R-W081#0` and `FBS3R-W081#1` (ARCHIVE_AUDIT.json, status OPEN).

Original audit text #0: «Смена общего лапласиана графа при фиксированных кинетических
коэффициентах не выравнивает скорости полей.»  Paper, Prop. 3: *For every nonzero eigenmode of
`L`, the ratio of squared frequencies is `α₁/α₂` … Changing `W` while keeping distinct `α₁` and
`α₂` fixed cannot make the two speeds coincide.*

Original audit text #1: «Необходимое и достаточное условие общего характеристического конуса для
квадратичной модели со щелью.»  Paper, Thm 4: *all `r` massless branches have the same leading
characteristic cone iff `D₀₀ = v² I_r` for some `v² > 0`.*

## Proved
* `mode_solves_iff`: for any real matrix `L` (any network `W`), any eigenvector `z ≠ 0`,
  `L z = ν z`, the standing wave `φ(t) = cos(ω t) z` solves `φ'' + α L φ = 0` iff `ω² = α ν`
  (`second_deriv_cos` supplies `φ'' = -ω² φ`).
* `speed_ratio_indep` (Prop. 3): if both fields `φ_a'' + α_a L φ_a = 0` (`α_a > 0`) carry the
  same eigenmode `z ≠ 0` with `ν ≠ 0` at frequencies `ω_a`, then `ω₁²/ω₂² = α₁/α₂`; hence for
  `α₁ ≠ α₂` the frequencies differ, whatever `L` is.
* `common_cone_iff` (Thm 4): for `D` positive definite of size `r ≥ 1`: there is `c² > 0` with
  `det(s·I − t·D) = 0 ↔ s = t c²` for all `t > 0`, `s` (i.e. one common cone `ω² = c² t`,
  `t = β h(k,k)`) iff `D = v²·I` for some `v² > 0`.
-/

namespace APEX.Archive.W081

open Matrix Real

/-- `t ↦ cos (ω t)` has second derivative `-ω² cos (ω t)`. -/
theorem second_deriv_cos (ω t : ℝ) :
    HasDerivAt (fun t => -(ω * Real.sin (ω * t))) (-(ω ^ 2) * Real.cos (ω * t)) t ∧
    HasDerivAt (fun t => Real.cos (ω * t)) (-(ω * Real.sin (ω * t))) t := by
  constructor
  · have h := ((hasDerivAt_id' t).const_mul ω).sin
    have h2 := h.const_mul ω
    have h3 := h2.neg
    convert h3 using 1
    ring
  · have h := ((hasDerivAt_id' t).const_mul ω).cos
    convert h using 1
    ring

variable {n : Type*} [Fintype n]

/-- The standing wave `cos(ω t)·z` on an eigenvector solves `φ'' + α L φ = 0` iff `ω² = α ν`. -/
theorem mode_solves_iff (L : Matrix n n ℝ) (z : n → ℝ) (hz : z ≠ 0) (ν α ω : ℝ)
    (hLz : L *ᵥ z = ν • z) :
    (∀ t : ℝ, -(ω ^ 2) • (Real.cos (ω * t) • z) + α • (L *ᵥ (Real.cos (ω * t) • z)) = 0) ↔
      ω ^ 2 = α * ν := by
  have key : ∀ t, -(ω ^ 2) • (Real.cos (ω * t) • z) + α • (L *ᵥ (Real.cos (ω * t) • z))
      = ((α * ν - ω ^ 2) * Real.cos (ω * t)) • z := by
    intro t
    rw [Matrix.mulVec_smul, hLz, smul_smul, smul_smul, smul_smul, ← add_smul]
    congr 1; ring
  constructor
  · intro h
    have h0 := h 0
    rw [key] at h0
    simp only [mul_zero, Real.cos_zero, mul_one] at h0
    rcases smul_eq_zero.mp h0 with h1 | h1
    · linarith
    · exact absurd h1 hz
  · intro h t
    rw [key, show α * ν - ω ^ 2 = 0 by linarith]
    simp

/-- **Prop. 3 of W081.** Same eigenmode, two fields with kinetic coefficients `α₁, α₂ > 0`:
the ratio of squared frequencies is `α₁/α₂`, independent of the network `L`. -/
theorem speed_ratio_indep (L : Matrix n n ℝ) (z : n → ℝ) (hz : z ≠ 0) (ν α₁ α₂ ω₁ ω₂ : ℝ)
    (hLz : L *ᵥ z = ν • z) (hν : ν ≠ 0) (h₁ : 0 < α₁) (h₂ : 0 < α₂)
    (s₁ : ∀ t : ℝ, -(ω₁ ^ 2) • (Real.cos (ω₁ * t) • z) + α₁ • (L *ᵥ (Real.cos (ω₁ * t) • z)) = 0)
    (s₂ : ∀ t : ℝ, -(ω₂ ^ 2) • (Real.cos (ω₂ * t) • z) + α₂ • (L *ᵥ (Real.cos (ω₂ * t) • z)) = 0) :
    ω₁ ^ 2 / ω₂ ^ 2 = α₁ / α₂ ∧ (α₁ ≠ α₂ → ω₁ ^ 2 ≠ ω₂ ^ 2) := by
  have e₁ := (mode_solves_iff L z hz ν α₁ ω₁ hLz).1 s₁
  have e₂ := (mode_solves_iff L z hz ν α₂ ω₂ hLz).1 s₂
  refine ⟨?_, ?_⟩
  · rw [e₁, e₂]; field_simp
  · intro hne h
    apply hne
    have : α₁ * ν = α₂ * ν := by rw [← e₁, ← e₂, h]
    exact mul_right_cancel₀ hν this

/-- **Thm 4 of W081 (common characteristic cone).** -/
theorem common_cone_iff {r : ℕ} (hr : 0 < r) (D : Matrix (Fin r) (Fin r) ℝ) (hD : D.PosDef) :
    (∃ c2 : ℝ, 0 < c2 ∧ ∀ t > (0 : ℝ), ∀ s : ℝ, (s • (1 : Matrix (Fin r) (Fin r) ℝ) - t • D).det = 0 ↔
        s = t * c2) ↔
      ∃ v2 : ℝ, 0 < v2 ∧ D = v2 • (1 : Matrix (Fin r) (Fin r) ℝ) := by
  constructor
  · rintro ⟨c2, hc2, h⟩
    refine ⟨c2, hc2, ?_⟩
    have hH : D.IsHermitian := hD.1
    -- every eigenvalue equals c2
    have hdet : ∀ s : ℝ, (s • (1 : Matrix (Fin r) (Fin r) ℝ) - D).det = ∏ i, (s - hH.eigenvalues i) := by
      intro s
      have := congrArg (fun p => Polynomial.eval s p) hH.charpoly_eq
      simp only [Matrix.eval_charpoly, Polynomial.eval_prod, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C] at this
      have e : (s • (1 : Matrix (Fin r) (Fin r) ℝ)) = Matrix.scalar (Fin r) s := by
        ext i j; simp [Matrix.scalar_apply, Matrix.one_apply, Matrix.diagonal_apply]
      rw [e, this]; rfl
    have hev : ∀ i, hH.eigenvalues i = c2 := by
      intro i
      have h1 := (h 1 one_pos (hH.eigenvalues i)).1
      rw [one_smul, hdet] at h1
      have : ∏ j, (hH.eigenvalues i - hH.eigenvalues j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
      simpa using h1 this
    have hdiag : (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) : Matrix (Fin r) (Fin r) ℝ)
        = algebraMap ℝ _ c2 := by
      ext i j
      simp [Matrix.diagonal_apply, hev, Matrix.algebraMap_matrix_apply]
    rw [hH.spectral_theorem, hdiag, AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one]
  · rintro ⟨v2, hv2, rfl⟩
    refine ⟨v2, hv2, fun t _ s => ?_⟩
    have : s • (1 : Matrix (Fin r) (Fin r) ℝ) - t • v2 • (1 : Matrix (Fin r) (Fin r) ℝ)
        = (s - t * v2) • (1 : Matrix (Fin r) (Fin r) ℝ) := by
      rw [smul_smul, ← sub_smul]
    rw [this, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    constructor
    · intro h0
      have := pow_eq_zero_iff (n := r) (a := s - t * v2) (by omega) |>.1 h0
      linarith
    · intro h0; rw [h0, sub_self, zero_pow (by omega)]

end APEX.Archive.W081

