import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Positivity

/-!
# FBS3R-W084 (2026-09-20, *Finite-Dimensional Spectral Closure and a Relative Forced Singular
Branch for Navier–Stokes on the Round Three-Sphere*)

Audit claim `FBS3R-W084#0` (status OPEN). Original audit text:
«Критерий конечной редукции: AW ⊂ W, Q(W,W) ⊂ W ⇔ ‖D_W‖_HS = 0.»
Paper, eq. (2): `D_W = ((I − Π_W) A e_i, (I − Π_W) Q(e_i, e_j))_{i,j}` for an orthonormal basis
`(e_i)` of `W`, with `‖D_W‖²_HS = Σ_i ‖(I−Π_W)Ae_i‖² + Σ_{i,j} ‖(I−Π_W)Q(e_i,e_j)‖²`.

## Proved
`finite_reduction_iff`: for a real inner-product space `E`, a finite-dimensional subspace `W`,
any linear `A` and bilinear `Q`, and **any** finite family `e` spanning `W` (in particular an
orthonormal basis), `A W ⊆ W ∧ Q(W,W) ⊆ W` iff
`Σ_i ‖(I−Π_W) A e_i‖² + Σ_{i,j} ‖(I−Π_W) Q(e_i,e_j)‖² = 0`, with `Π_W = W.starProjection`.
(The family need not be orthonormal; for an orthonormal basis the sum is `‖D_W‖²_HS`.)
This is exactly the paper's criterion `‖D_W‖_HS = 0` (with the HS norm written as in eq. (3)).
-/

namespace APEX.Archive.W084

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Residual `(I − Π_W) v`. -/
noncomputable def res (W : Submodule ℝ E) [W.HasOrthogonalProjection] (v : E) : E :=
  v - W.starProjection v

theorem res_eq_zero_iff (W : Submodule ℝ E) [W.HasOrthogonalProjection] (v : E) :
    res W v = 0 ↔ v ∈ W := by
  rw [res, sub_eq_zero, eq_comm, Submodule.starProjection_eq_self_iff]

/-- Image of a span lands in `W` iff the generators do. -/
theorem span_maps_iff {ι : Type*} (f : E →ₗ[ℝ] E) (e : ι → E) (W : Submodule ℝ E) :
    (∀ w ∈ Submodule.span ℝ (Set.range e), f w ∈ W) ↔ ∀ i, f (e i) ∈ W := by
  constructor
  · intro h i; exact h _ (Submodule.subset_span ⟨i, rfl⟩)
  · intro h w hw
    have : Submodule.span ℝ (Set.range e) ≤ W.comap f := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact h i
    exact this hw

/-- **Finite-reduction criterion of W084 (`‖D_W‖_HS = 0`).** -/
theorem finite_reduction_iff {ι : Type*} [Fintype ι] (W : Submodule ℝ E) [FiniteDimensional ℝ W]
    (e : ι → E) (hspan : Submodule.span ℝ (Set.range e) = W)
    (A : E →ₗ[ℝ] E) (Q : E →ₗ[ℝ] E →ₗ[ℝ] E) :
    ((∀ w ∈ W, A w ∈ W) ∧ ∀ x ∈ W, ∀ y ∈ W, Q x y ∈ W) ↔
      (∑ i, ‖res W (A (e i))‖ ^ 2 + ∑ i, ∑ j, ‖res W (Q (e i) (e j))‖ ^ 2) = 0 := by
  have h1 : (∀ w ∈ W, A w ∈ W) ↔ ∀ i, A (e i) ∈ W := by
    rw [← span_maps_iff A e W, hspan]
  have h2 : (∀ x ∈ W, ∀ y ∈ W, Q x y ∈ W) ↔ ∀ i j, Q (e i) (e j) ∈ W := by
    constructor
    · intro h i j
      exact h _ (hspan ▸ Submodule.subset_span ⟨i, rfl⟩) _ (hspan ▸ Submodule.subset_span ⟨j, rfl⟩)
    · intro h x hx y hy
      -- first fix generators in the first slot, then extend
      have step1 : ∀ i, ∀ y ∈ W, Q (e i) y ∈ W := by
        intro i y hy
        exact (span_maps_iff (Q (e i)) e W).2 (h i) y (hspan ▸ hy)
      have step2 : ∀ x ∈ W, Q x y ∈ W := by
        intro x hx
        simpa using (span_maps_iff (Q.flip y) e W).2 (fun i => by
          simpa using step1 i y hy) x (hspan ▸ hx)
      exact step2 x hx
  rw [h1, h2]
  have hA : ∀ i, 0 ≤ ‖res W (A (e i))‖ ^ 2 := fun i => by positivity
  have hQ : ∀ i j, 0 ≤ ‖res W (Q (e i) (e j))‖ ^ 2 := fun i j => by positivity
  have hQs : ∀ i, 0 ≤ ∑ j, ‖res W (Q (e i) (e j))‖ ^ 2 :=
    fun i => Finset.sum_nonneg fun j _ => hQ i j
  rw [add_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun i _ => hA i)
      (Finset.sum_nonneg fun i _ => hQs i),
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hA i),
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hQs i)]
  simp only [Finset.mem_univ, true_implies]
  have hQ' : ∀ i, (∑ j, ‖res W (Q (e i) (e j))‖ ^ 2 = 0) ↔ ∀ j, Q (e i) (e j) ∈ W := by
    intro i
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hQ i j)]
    simp [res_eq_zero_iff]
  simp only [hQ', pow_eq_zero_iff two_ne_zero, norm_eq_zero, res_eq_zero_iff]

end APEX.Archive.W084

