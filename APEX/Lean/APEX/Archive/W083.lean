import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.Order.Field

/-!
# FBS3R-W083 (2026-09-11, *Field Reconstruction and Curvature Identifiability from Spherical Maps
in a Closed Spatial Geometry*)

Audit claim `FBS3R-W083#2` (status OPEN; related: APEX-COS-1 `nonident_local`).
Original audit text: «Точная локальная статистическая вырожденность.»
Paper, Thm 6: *Fix `χ₀ ∈ (0,π)` and any strictly positive `P⁽⁰⁾`. There is an open interval
around `χ₀` on which `P(χ) = M(χ)⁻¹ M(χ₀) P⁽⁰⁾ > 0` and the entire Gaussian sky distribution is
unchanged. The Fisher information for `χ` after profiling over all `P_n` is identically zero.*
(`M` upper triangular with diagonal `a_ℓℓ² sin^{2ℓ} χ > 0`; band powers `C = M P`.)

## Proved
* `exact_local_degeneracy`: for any matrix family `M : ℝ → Matrix (Fin N) (Fin N) ℝ` that is
  continuous at `χ₀ ∈ (0,π)` and upper triangular with strictly positive diagonal on `(0,π)`,
  and any `P⁽⁰⁾ > 0`: eventually near `χ₀`, `P(χ) = M(χ)⁻¹ M(χ₀) P⁽⁰⁾` is strictly positive and
  reproduces the band powers exactly, `M(χ) P(χ) = M(χ₀) P⁽⁰⁾` (so the zero-mean Gaussian sky,
  which is determined by its covariance, is unchanged).
* `profiled_fisher_zero`: for a Fisher matrix of the form `Jᵀ W J` (any symmetric invertible
  weight `W`, e.g. the Gaussian weights `(2ℓ+1)/(2C_ℓ²)`), with nuisance Jacobian `M` (the band
  power columns, `∂C/∂P_n = M e_n`) invertible and an arbitrary χ-score `∂C/∂χ = M′P`, the
  profiled (Schur-complement) information `I_χχ − I_χPᵀ I_PP⁻¹ I_χP` is exactly `0`.
Variant: the paper's specific radial functions `r_nℓ(χ)` are abstracted to the hypotheses above
(triangularity, positive diagonal, continuity); the change of variables `χ = d/R` is not stated.
-/

namespace APEX.Archive.W083

open Matrix Filter Topology

variable {N : ℕ}

theorem det_pos_of_triangular (A : Matrix (Fin N) (Fin N) ℝ) (htri : ∀ i j, j < i → A i j = 0)
    (hdiag : ∀ i, 0 < A i i) : 0 < A.det := by
  rw [det_of_isUpperTriangular (fun i j h => htri i j h)]
  exact Finset.prod_pos fun i _ => hdiag i

/-- **Thm 6 (first part), W083.** -/
theorem exact_local_degeneracy (M : ℝ → Matrix (Fin N) (Fin N) ℝ) (χ₀ : ℝ)
    (hχ₀ : χ₀ ∈ Set.Ioo 0 Real.pi) (hcont : ContinuousAt M χ₀)
    (htri : ∀ χ i j, j < i → M χ i j = 0) (hdiag : ∀ χ ∈ Set.Ioo 0 Real.pi, ∀ i, 0 < M χ i i)
    (P₀ : Fin N → ℝ) (hP : ∀ i, 0 < P₀ i) :
    ∀ᶠ χ in 𝓝 χ₀, (∀ i, 0 < ((M χ)⁻¹ *ᵥ (M χ₀ *ᵥ P₀)) i) ∧
      M χ *ᵥ ((M χ)⁻¹ *ᵥ (M χ₀ *ᵥ P₀)) = M χ₀ *ᵥ P₀ := by
  have hopen : Set.Ioo 0 Real.pi ∈ 𝓝 χ₀ := isOpen_Ioo.mem_nhds hχ₀
  have hdet : ∀ χ ∈ Set.Ioo 0 Real.pi, (M χ).det ≠ 0 := fun χ hχ =>
    (det_pos_of_triangular _ (htri χ) (hdiag χ hχ)).ne'
  -- continuity of χ ↦ M(χ)⁻¹ M(χ₀) P₀ at χ₀
  have hinv : ContinuousAt (fun χ => (M χ)⁻¹) χ₀ := by
    have h1 : ContinuousAt Inv.inv (M χ₀) := by
      apply continuousAt_matrix_inv
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (hdet χ₀ hχ₀)
    exact h1.comp hcont
  have hv : ContinuousAt (fun χ => (M χ)⁻¹ *ᵥ (M χ₀ *ᵥ P₀)) χ₀ :=
    (continuous_id.matrix_mulVec continuous_const).continuousAt.comp hinv
  have hv0 : (M χ₀)⁻¹ *ᵥ (M χ₀ *ᵥ P₀) = P₀ := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hdet χ₀ hχ₀)),
      Matrix.one_mulVec]
  have hpos : ∀ i, ∀ᶠ χ in 𝓝 χ₀, 0 < ((M χ)⁻¹ *ᵥ (M χ₀ *ᵥ P₀)) i := by
    intro i
    have hc : ContinuousAt (fun χ => ((M χ)⁻¹ *ᵥ (M χ₀ *ᵥ P₀)) i) χ₀ :=
      (continuous_apply i).continuousAt.comp hv
    have : 0 < ((M χ₀)⁻¹ *ᵥ (M χ₀ *ᵥ P₀)) i := by rw [hv0]; exact hP i
    exact hc.eventually (lt_mem_nhds this)
  have hall : ∀ᶠ χ in 𝓝 χ₀, ∀ i, 0 < ((M χ)⁻¹ *ᵥ (M χ₀ *ᵥ P₀)) i :=
    Filter.eventually_all.2 hpos
  filter_upwards [hall, hopen] with χ h1 h2
  refine ⟨h1, ?_⟩
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hdet χ h2)),
    Matrix.one_mulVec]

/-- **Thm 6 (Fisher part), W083: profiled Fisher information for `χ` vanishes.** -/
theorem profiled_fisher_zero (Mχ : Matrix (Fin N) (Fin N) ℝ) (hM : IsUnit Mχ.det)
    (j₀ : Fin N → ℝ) (W : Matrix (Fin N) (Fin N) ℝ) (hWs : Wᵀ = W) (hW : IsUnit W.det) :
    let G := Mχᵀ * W * Mχ
    let b := Mχᵀ *ᵥ (W *ᵥ j₀)
    j₀ ⬝ᵥ (W *ᵥ j₀) - b ⬝ᵥ (G⁻¹ *ᵥ b) = 0 := by
  intro G b
  set c := Mχ⁻¹ *ᵥ j₀ with hc
  have hj : j₀ = Mχ *ᵥ c := by
    rw [hc, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM, Matrix.one_mulVec]
  have hG : IsUnit G.det := by
    simp only [G, Matrix.det_mul, Matrix.det_transpose]
    exact (hM.mul hW).mul hM
  have hb : b = G *ᵥ c := by
    simp only [b, G, hj, Matrix.mulVec_mulVec]
  have hGs : Gᵀ = G := by
    simp only [G, Matrix.transpose_mul, Matrix.transpose_transpose, hWs, Matrix.mul_assoc]
  have h1 : G⁻¹ *ᵥ b = c := by
    rw [hb, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hG, Matrix.one_mulVec]
  rw [h1]
  have h2 : j₀ ⬝ᵥ (W *ᵥ j₀) = c ⬝ᵥ (G *ᵥ c) := by
    have e : G *ᵥ c = Mχᵀ *ᵥ (W *ᵥ (Mχ *ᵥ c)) := by
      simp only [G, Matrix.mulVec_mulVec]; rw [Matrix.mul_assoc]
    rw [e, Matrix.dotProduct_mulVec c Mχᵀ, Matrix.vecMul_transpose, ← hj]
  rw [h2, hb, dotProduct_comm]; ring

end APEX.Archive.W083

