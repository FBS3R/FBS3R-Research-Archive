import APEX.Archive.W084
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# FBS3R-W084#0 — `CLOSURE_PLAN` form (*Finite-Dimensional Spectral Closure … Navier–Stokes on S³*)

Complements `APEX.Archive.W084.finite_reduction_iff` (any spanning family).
* `finite_reduction_iff_onb`: for an `OrthonormalBasis b` of a finite-dimensional `W`,
  `A W ⊆ W ∧ Q(W,W) ⊆ W ↔ Σ_i ‖P_{W⊥} A b_i‖² + Σ_{i,j} ‖P_{W⊥} Q(b_i,b_j)‖² = 0`
  (`P_{W⊥} = Wᗮ.orthogonalProjectionOnto`, i.e. `‖D_W‖²_HS = 0`).
* `finite_reduction_iff_HS`: the same with `‖D_W‖_HS = √(…) = 0`.
-/

namespace APEX.Archive.W084b

open APEX.Archive.W084

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem span_onb {ι : Type*} [Fintype ι] (W : Submodule ℝ E) (b : OrthonormalBasis ι ℝ W) :
    Submodule.span ℝ (Set.range fun i => (b i : E)) = W := by
  have h : (Set.range fun i => (b i : E)) = W.subtype '' Set.range b := by
    rw [← Set.range_comp]; rfl
  rw [h, Submodule.span_image, ← b.coe_toBasis, b.toBasis.span_eq, Submodule.map_subtype_top]

theorem norm_orth_proj (W : Submodule ℝ E) [W.HasOrthogonalProjection] (v : E) :
    ‖Wᗮ.orthogonalProjectionOnto v‖ = ‖res W v‖ := by
  rw [Submodule.orthogonalProjectionOnto_orthogonal]; rfl

/-- **Exact claim `FBS3R-W084#0`** in the `CLOSURE_PLAN` form: for an orthonormal basis `b` of a
finite-dimensional subspace `W`, `A W ⊆ W ∧ Q(W,W) ⊆ W` iff
`‖D_W‖²_HS = Σ_i ‖P_{W⊥} A b_i‖² + Σ_{i,j} ‖P_{W⊥} Q(b_i,b_j)‖² = 0`. -/
theorem finite_reduction_iff_onb {ι : Type*} [Fintype ι] (W : Submodule ℝ E) [FiniteDimensional ℝ W]
    (b : OrthonormalBasis ι ℝ W) (A : E →ₗ[ℝ] E) (Q : E →ₗ[ℝ] E →ₗ[ℝ] E) :
    ((∀ w ∈ W, A w ∈ W) ∧ ∀ x ∈ W, ∀ y ∈ W, Q x y ∈ W) ↔
      (∑ i, ‖Wᗮ.orthogonalProjectionOnto (A (b i))‖ ^ 2 +
        ∑ i, ∑ j, ‖Wᗮ.orthogonalProjectionOnto (Q (b i) (b j))‖ ^ 2) = 0 := by
  simp only [norm_orth_proj]
  exact finite_reduction_iff W (fun i => (b i : E)) (span_onb W b) A Q

/-- `‖D_W‖_HS = 0` (not squared) form. -/
theorem finite_reduction_iff_HS {ι : Type*} [Fintype ι] (W : Submodule ℝ E) [FiniteDimensional ℝ W]
    (b : OrthonormalBasis ι ℝ W) (A : E →ₗ[ℝ] E) (Q : E →ₗ[ℝ] E →ₗ[ℝ] E) :
    ((∀ w ∈ W, A w ∈ W) ∧ ∀ x ∈ W, ∀ y ∈ W, Q x y ∈ W) ↔
      Real.sqrt (∑ i, ‖Wᗮ.orthogonalProjectionOnto (A (b i))‖ ^ 2 +
        ∑ i, ∑ j, ‖Wᗮ.orthogonalProjectionOnto (Q (b i) (b j))‖ ^ 2) = 0 := by
  rw [finite_reduction_iff_onb W b A Q, Real.sqrt_eq_zero (by positivity)]

end APEX.Archive.W084b

