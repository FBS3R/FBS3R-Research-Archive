import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# FBS3R-W047 (2026-05-07, *Computable Multibranch Transfer Kernels for Endpoint Quantum
Usefulness*)

Audit claim `FBS3R-W047#3` (status OPEN). Original audit text: «При d ≥ 3 единой скалярной
видимости нет.»  Paper, Prop. 12: *For `d ≥ 3`, the collection of pair magnitudes `{|K_ij|}` and
diagonal entries `{K_ii}` does not determine the branch kernel up to branch gauge.
Gauge-invariant cycle phases remain.* Proof via the three-branch family `K(Φ) = η Q(Φ)`,
`Q(Φ) = [[1, q, q e^{−iΦ}], [q, 1, q], [q e^{iΦ}, q, 1]]`.

## Proved
* `cycle_invariant`: the cycle product `K₀₁ K₁₂ K₂₀` is invariant under every diagonal
  unitary (branch) gauge `K ↦ D K D*`.
* `no_scalar_visibility_d3`: for real `η ≠ 0`, `q ≠ 0` and `e^{iΦ} ≠ e^{iΦ'}`, the matrices
  `K(Φ)`, `K(Φ')` are Hermitian, have identical entrywise moduli (hence identical pair
  magnitudes and diagonals), but are **not** gauge equivalent.
Only the case `d = 3` (the paper's witness family) is formalised; for `d > 3` one would pad by
a direct sum, which is not done here.
-/

namespace APEX.Archive.W047

open Complex Matrix

/-- The paper's family `K(Φ) = η Q(Φ)`. -/
noncomputable def K (η q Φ : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(η : ℂ), η * q, η * q * exp (-(Φ * I));
     η * q, η, η * q;
     η * q * exp (Φ * I), η * q, η]

theorem cycle_invariant (A B : Matrix (Fin 3) (Fin 3) ℂ) (d : Fin 3 → ℂ)
    (hd : ∀ i, ‖d i‖ = 1) (h : ∀ i j, B i j = d i * A i j * star (d j)) :
    B 0 1 * B 1 2 * B 2 0 = A 0 1 * A 1 2 * A 2 0 := by
  have e : ∀ i, star (d i) * d i = 1 := by
    intro i
    have := Complex.mul_conj' (d i)
    rw [hd i] at this
    simpa [mul_comm] using this
  rw [h 0 1, h 1 2, h 2 0]
  calc d 0 * A 0 1 * star (d 1) * (d 1 * A 1 2 * star (d 2)) * (d 2 * A 2 0 * star (d 0))
      = (A 0 1 * A 1 2 * A 2 0) * ((star (d 1) * d 1) * (star (d 2) * d 2) * (star (d 0) * d 0)) := by
        ring
    _ = A 0 1 * A 1 2 * A 2 0 := by rw [e, e, e]; ring

theorem K_cycle (η q Φ : ℝ) : K η q Φ 0 1 * K η q Φ 1 2 * K η q Φ 2 0 = (η * q) ^ 3 * exp (Φ * I) := by
  simp [K]; ring

theorem K_hermitian (η q Φ : ℝ) : (K η q Φ).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [K, Matrix.conjTranspose_apply, ← Complex.exp_conj, Complex.conj_ofReal]

/-- **Prop. 12 of W047 (three-branch witness).** -/
theorem no_scalar_visibility_d3 (η q Φ Φ' : ℝ) (hη : η ≠ 0) (hq : q ≠ 0)
    (hΦ : exp (Φ * I) ≠ exp (Φ' * I)) :
    (K η q Φ).IsHermitian ∧ (K η q Φ').IsHermitian ∧
    (∀ i j, ‖K η q Φ i j‖ = ‖K η q Φ' i j‖) ∧
    ¬ ∃ d : Fin 3 → ℂ, (∀ i, ‖d i‖ = 1) ∧ ∀ i j, K η q Φ' i j = d i * K η q Φ i j * star (d j) := by
  refine ⟨K_hermitian _ _ _, K_hermitian _ _ _, ?_, ?_⟩
  · intro i j
    have n1 : ‖exp (-(Φ * I))‖ = 1 := by
      rw [show -(↑Φ * I) = ((-Φ : ℝ) : ℂ) * I by push_cast; ring]; exact norm_exp_ofReal_mul_I _
    have n2 : ‖exp (-(Φ' * I))‖ = 1 := by
      rw [show -(↑Φ' * I) = ((-Φ' : ℝ) : ℂ) * I by push_cast; ring]; exact norm_exp_ofReal_mul_I _
    fin_cases i <;> fin_cases j <;> simp [K, n1, n2, norm_exp_ofReal_mul_I]
  · rintro ⟨d, hd, h⟩
    have := cycle_invariant _ _ d hd h
    rw [K_cycle, K_cycle] at this
    have hne : ((η : ℂ) * q) ^ 3 ≠ 0 := pow_ne_zero _ (mul_ne_zero (by exact_mod_cast hη) (by exact_mod_cast hq))
    exact hΦ (mul_left_cancel₀ hne this).symm

/-- Existence form (the statement proposed in `CLOSURE_PLAN.json`). -/
theorem exists_no_scalar_visibility :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℂ, A.IsHermitian ∧ B.IsHermitian ∧ (∀ i j, ‖A i j‖ = ‖B i j‖) ∧
      ¬ ∃ d : Fin 3 → ℂ, (∀ i, ‖d i‖ = 1) ∧ ∀ i j, B i j = d i * A i j * star (d j) := by
  refine ⟨K 1 1 0, K 1 1 Real.pi, no_scalar_visibility_d3 1 1 0 Real.pi one_ne_zero one_ne_zero ?_⟩
  rw [Complex.exp_pi_mul_I]; simp; norm_num

end APEX.Archive.W047

