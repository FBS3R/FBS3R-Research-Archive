import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# FBS3R-W038#2 — exact closure (*Hierarchical Bethe-Type States on Fibonacci Graphs over S³*)

Audit claim `FBS3R-W038#2`: «Рекурсия характеристического многочлена через дополнение Шура;
резольвентное уравнение; оценки нормы.»  Extends `APEX.Archive.W038` (which proved eq. (17) for
`Fin p`, `Fin q` blocks) to every statement of Sect. 4 of the paper.

## Proved (all over `ℝ`, any finite index types `ι` (old vertices) and `κ` (new vertices))
* `schur_general` (Thm 2): `det(λI − [[A,B],[Bᵀ,0]]) = det(λI−A)·det(λI − Bᵀ(λI−A)⁻¹B)` for
  every coupling `B` and every `λ` with `λI − A` invertible.
* `charpoly_recursion` (Thm 3, eq. 17, every real `λ`, `q = |κ| ≥ 1`):
  `χ_{n+1}(λ) = λ^{q−1}(λ χ_n(λ) − q·1ᵀadj(λI−A)1)`; `charpoly_next`: the same as an identity in
  `ℝ[X]`; `charpoly_recursion_rat`: the `CLOSURE_PLAN` statement verbatim over `ℚ`.
* `charpoly_recursion_resolvent` (Thm 3, eq. 18): away from the spectrum of `A`,
  `χ_{n+1} = χ_n λ^{q−1}(λ − q g_n)`, `g_n = 1ᵀ(λI−A)⁻¹1`.
* `zero_mode_multiplicity` (Cor. zero-mode): `rootMultiplicity 0 χ_{n+1} ≥ q − 1`.
* `resolvent_equation` (Cor. resolvent): for `λ ≠ 0`, `χ_n(λ) ≠ 0`:
  `χ_{n+1}(λ) = 0 ↔ λ = q g_n(λ)`.
* `norm_nextM_le` (Prop. norm bound, eq. normbound), `ℓ²` operator norm:
  `‖A_{n+1}‖ ≤ ‖A_n‖ + √(F_n F_{n−1})`.
* The Fibonacci hierarchy itself: vertex types `T k` (`|T k| = fib (k+4)`, i.e. `F₁ = 3`, `F₂ = 5`,
  `F_{n+1} = F_n + F_{n−1}`, `card_T`), arbitrary base `A₁` on 3 vertices, `Ahier A₁ k`;
  `hier_charpoly`, `hier_zero_mode`, `hier_norm_step` are the above on the hierarchy and
  `hier_norm_bigO` (eq. normasymp): `‖A_{k}‖ ≤ (‖A₁‖ + φ⁵) φ^k`, i.e. `‖A_n‖ = O(φⁿ)`.
Not stated: equality `‖B_n‖ = √(F_n F_{n−1})` (only `≤` is needed for the proposition).
-/

set_option linter.unusedSectionVars false

namespace APEX.Archive.W038b

open Matrix Polynomial

section generic

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- All-ones block. -/
def Jm (ι κ : Type*) : Matrix ι κ ℝ := Matrix.of fun _ _ => 1

/-- Maximally coupled step `fromBlocks A J Jᵀ 0`. -/
def nextM (A : Matrix ι ι ℝ) (κ : Type*) [Fintype κ] : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ :=
  fromBlocks A (Jm ι κ) (Jm ι κ)ᵀ 0

/-- `q_n = 1ᵀ adj(M) 1`. -/
noncomputable def qn (M : Matrix ι ι ℝ) : ℝ := (fun _ => (1 : ℝ)) ⬝ᵥ (adjugate M *ᵥ fun _ => 1)

/-- `g_n = 1ᵀ M⁻¹ 1`. -/
noncomputable def gn (M : Matrix ι ι ℝ) : ℝ := (fun _ => (1 : ℝ)) ⬝ᵥ (M⁻¹ *ᵥ fun _ => 1)

theorem sub_nextM (A : Matrix ι ι ℝ) (l : ℝ) :
    l • (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) - nextM A κ
      = fromBlocks (l • 1 - A) (-Jm ι κ) (-(Jm ι κ)ᵀ) (l • 1) := by
  ext (i | i) (j | j) <;> simp [nextM, Jm, Matrix.one_apply, Matrix.sub_apply]

/-- **Thm 2 (general Schur-complement recursion)**: for any coupling `B` and any `λ` with
`λI − A` invertible, `det(λI − [[A,B],[Bᵀ,0]]) = det(λI − A) · det(λI − Bᵀ(λI − A)⁻¹B)`. -/
theorem schur_general (A : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (l : ℝ)
    (hM : IsUnit (l • (1 : Matrix ι ι ℝ) - A).det) :
    (l • (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) - fromBlocks A B Bᵀ 0).det
      = (l • (1 : Matrix ι ι ℝ) - A).det *
          (l • (1 : Matrix κ κ ℝ) - Bᵀ * (l • (1 : Matrix ι ι ℝ) - A)⁻¹ * B).det := by
  have e : l • (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) - fromBlocks A B Bᵀ 0
      = fromBlocks (l • 1 - A) (-B) (-Bᵀ) (l • 1) := by
    ext (i | i) (j | j) <;> simp [Matrix.one_apply, Matrix.sub_apply]
  have := (l • (1 : Matrix ι ι ℝ) - A).invertibleOfIsUnitDet hM
  rw [e, det_fromBlocks₁₁, invOf_eq_nonsing_inv]
  congr 2
  simp [Matrix.neg_mul, Matrix.mul_neg]

theorem recursion_generic (A : Matrix ι ι ℝ) (hq : 0 < Fintype.card κ) (l : ℝ) (hl : l ≠ 0)
    (hM : (l • 1 - A).det ≠ 0) :
    (l • (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) - nextM A κ).det
      = l ^ (Fintype.card κ - 1) * (l * (l • 1 - A).det - Fintype.card κ * qn (l • 1 - A)) := by
  set M := l • (1 : Matrix ι ι ℝ) - A
  let _ : Invertible (l • (1 : Matrix κ κ ℝ)) :=
    ⟨l⁻¹ • 1, by rw [smul_mul_smul_comm, inv_mul_cancel₀ hl, one_mul, one_smul],
      by rw [smul_mul_smul_comm, mul_inv_cancel₀ hl, one_mul, one_smul]⟩
  rw [sub_nextM, det_fromBlocks₂₂]
  have hinv : ⅟(l • (1 : Matrix κ κ ℝ)) = l⁻¹ • 1 := rfl
  rw [hinv]
  have e1 : M - -Jm ι κ * (l⁻¹ • (1 : Matrix κ κ ℝ)) * -(Jm ι κ)ᵀ
      = M + replicateCol Unit (fun _ : ι => -(Fintype.card κ : ℝ) / l) *
          replicateRow Unit (fun _ : ι => (1 : ℝ)) := by
    ext i j
    simp [Matrix.mul_apply, Jm, sub_eq_add_neg, div_eq_mul_inv]
  rw [e1, det_add_replicateCol_mul_replicateRow (isUnit_iff_ne_zero.mpr hM)]
  have h11 : ∀ (v u : ι → ℝ), (1 + replicateRow Unit v * M⁻¹ * replicateCol Unit u).det
      = 1 + v ⬝ᵥ (M⁻¹ *ᵥ u) := by
    intro v u
    rw [Matrix.det_unique]
    simp [Matrix.mul_apply, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]; simp only [mul_assoc]
  rw [h11, det_smul, det_one, mul_one, inv_def, Ring.inverse_eq_inv']
  unfold qn
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hv : (fun _ : ι => -(Fintype.card κ : ℝ) / l) =
      (-(Fintype.card κ : ℝ) / l) • (fun _ : ι => (1 : ℝ)) := by
    funext i; simp
  rw [hv, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card κ = k + 1 := ⟨Fintype.card κ - 1, by omega⟩
  rw [hk]
  simp only [Nat.add_sub_cancel, pow_succ]
  push_cast
  field_simp
  ring

theorem det_smul_sub_eq_eval (A : Matrix ι ι ℝ) (l : ℝ) :
    (l • (1 : Matrix ι ι ℝ) - A).det = A.charpoly.eval l := by
  rw [Matrix.eval_charpoly]
  congr 1
  ext i j; simp [Matrix.scalar_apply, Matrix.one_apply, Matrix.diagonal_apply]

theorem continuous_qn (A : Matrix ι ι ℝ) :
    Continuous fun l : ℝ => qn (l • (1 : Matrix ι ι ℝ) - A) := by
  have hM : Continuous fun l : ℝ => l • (1 : Matrix ι ι ℝ) - A :=
    (continuous_id.smul continuous_const).sub continuous_const
  have hadj := hM.matrix_adjugate
  simp only [qn, dotProduct, Matrix.mulVec, one_mul, mul_one]
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact (continuous_apply j).comp ((continuous_apply i).comp hadj)

/-- **Thm 3, eq. (17)**, for every real `λ`, any index types (`q = |κ| ≥ 1`). -/
theorem charpoly_recursion (A : Matrix ι ι ℝ) (hq : 0 < Fintype.card κ) (l : ℝ) :
    (l • (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) - nextM A κ).det
      = l ^ (Fintype.card κ - 1) * (l * (l • 1 - A).det - Fintype.card κ * qn (l • 1 - A)) := by
  set bad : Set ℝ := {0} ∪ {x | A.charpoly.IsRoot x} with hbad
  have hfin : bad.Finite :=
    (Set.finite_singleton 0).union (Polynomial.finite_setOfPred_isRoot (A.charpoly_monic.ne_zero))
  have hdense : Dense badᶜ := hfin.countable.dense_compl ℝ
  have hf : Continuous fun l : ℝ =>
      (l • (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) - nextM A κ).det :=
    ((continuous_id.smul continuous_const).sub continuous_const).matrix_det
  have hdetc : Continuous fun l : ℝ => (l • (1 : Matrix ι ι ℝ) - A).det :=
    ((continuous_id.smul continuous_const).sub continuous_const).matrix_det
  have hg : Continuous fun l : ℝ =>
      l ^ (Fintype.card κ - 1) * (l * (l • (1 : Matrix ι ι ℝ) - A).det -
        Fintype.card κ * qn (l • 1 - A)) :=
    (continuous_pow _).mul ((continuous_id.mul hdetc).sub (continuous_const.mul (continuous_qn A)))
  have := Continuous.ext_on hdense hf hg (fun x hx => by
    simp only [hbad, Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      not_or, Polynomial.IsRoot.def] at hx
    refine recursion_generic A hq x hx.1 ?_
    rw [det_smul_sub_eq_eval]; exact hx.2)
  exact congrFun this l

theorem qn_eq_det_mul_gn (M : Matrix ι ι ℝ) (hM : M.det ≠ 0) : qn M = M.det * gn M := by
  have e : M.adjugate = M.det • M⁻¹ := by
    rw [Matrix.inv_def, smul_smul, Ring.inverse_eq_inv', mul_inv_cancel₀ hM, one_smul]
  unfold qn gn
  rw [e, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- **Thm 3, eq. (18)** (resolvent form): away from the spectrum of `A`,
`χ_{n+1}(λ) = χ_n(λ) λ^{q−1} (λ − q g_n(λ))`. -/
theorem charpoly_recursion_resolvent (A : Matrix ι ι ℝ) (hq : 0 < Fintype.card κ) (l : ℝ)
    (hM : (l • (1 : Matrix ι ι ℝ) - A).det ≠ 0) :
    (l • (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) - nextM A κ).det
      = (l • (1 : Matrix ι ι ℝ) - A).det * l ^ (Fintype.card κ - 1) *
          (l - Fintype.card κ * gn (l • 1 - A)) := by
  rw [charpoly_recursion A hq l, qn_eq_det_mul_gn _ hM]; ring

/-- **Corollary (resolvent equation for the nonzero branches)**: a nonzero `λ` that is not a root
of `χ_n` is an eigenvalue of `A_{n+1}` (`χ_{n+1}(λ) = 0`) iff `λ = q g_n(λ)`. -/
theorem resolvent_equation (A : Matrix ι ι ℝ) (hq : 0 < Fintype.card κ) (l : ℝ) (hl : l ≠ 0)
    (hM : (l • (1 : Matrix ι ι ℝ) - A).det ≠ 0) :
    (l • (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) - nextM A κ).det = 0 ↔
      l = Fintype.card κ * gn (l • 1 - A) := by
  rw [charpoly_recursion_resolvent A hq l hM, mul_eq_zero, mul_eq_zero, sub_eq_zero]
  simp [hM, hl]

/-- The polynomial `1ᵀ adj(X·I − A) 1 ∈ ℝ[X]`. -/
noncomputable def qpoly (A : Matrix ι ι ℝ) : ℝ[X] := ∑ i, ∑ j, (charmatrix A).adjugate i j

theorem eval_qpoly (A : Matrix ι ι ℝ) (l : ℝ) : (qpoly A).eval l = qn (l • 1 - A) := by
  have hmap : (charmatrix A).map (Polynomial.eval l) = l • (1 : Matrix ι ι ℝ) - A := by
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  have hadj : ∀ i j, ((charmatrix A).adjugate i j).eval l = (l • (1 : Matrix ι ι ℝ) - A).adjugate i j := by
    intro i j
    have := RingHom.map_adjugate (Polynomial.evalRingHom l) (charmatrix A)
    rw [← hmap]
    exact congrFun (congrFun this i) j
  simp only [qpoly, Polynomial.eval_finsetSum, hadj]
  simp [qn, dotProduct, Matrix.mulVec]

/-- **Polynomial identity (17)** in `ℝ[X]`. -/
theorem charpoly_next (A : Matrix ι ι ℝ) (hq : 0 < Fintype.card κ) :
    (nextM A κ).charpoly =
      X ^ (Fintype.card κ - 1) * (X * A.charpoly - C (Fintype.card κ : ℝ) * qpoly A) := by
  apply Polynomial.funext
  intro l
  rw [← det_smul_sub_eq_eval, charpoly_recursion A hq l]
  simp [eval_qpoly, det_smul_sub_eq_eval]

/-- **Corollary (zero-mode multiplicity)**: `0` is a root of `χ_{n+1}` of multiplicity at least
`q − 1`. -/
theorem zero_mode_multiplicity (A : Matrix ι ι ℝ) (hq : 0 < Fintype.card κ) :
    Fintype.card κ - 1 ≤ (nextM A κ).charpoly.rootMultiplicity 0 := by
  rw [Polynomial.le_rootMultiplicity_iff (nextM A κ).charpoly_monic.ne_zero, map_zero, sub_zero,
    charpoly_next A hq]
  exact dvd_mul_right _ _

/-- **`CLOSURE_PLAN` target form over `ℚ`** (`allOnes` blocks), deduced from the real version by
casting. -/
theorem charpoly_recursion_rat {p q : ℕ} (A : Matrix (Fin p) (Fin p) ℚ) (hq : 1 ≤ q) (l : ℚ) :
    (l • (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℚ) -
        fromBlocks A (Matrix.of fun _ _ => 1) (Matrix.of fun _ _ => 1) 0).det
      = l ^ (q - 1) * (l * (l • (1 : Matrix (Fin p) (Fin p) ℚ) - A).det -
          q * ((fun _ => (1 : ℚ)) ⬝ᵥ ((l • (1 : Matrix (Fin p) (Fin p) ℚ) - A).adjugate *ᵥ fun _ => 1))) := by
  have key := charpoly_recursion (A.map ((↑) : ℚ → ℝ)) (κ := Fin q) (by simp; omega) (l : ℝ)
  rw [Fintype.card_fin] at key
  apply Rat.cast_injective (α := ℝ)
  have hL : (l • (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℚ) -
        fromBlocks A (Matrix.of fun _ _ => 1) (Matrix.of fun _ _ => 1) 0).map ((↑) : ℚ → ℝ)
      = (l : ℝ) • (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) - nextM (A.map ((↑) : ℚ → ℝ)) (Fin q) := by
    ext (i | i) (j | j) <;> simp [nextM, Jm, Matrix.one_apply] <;> split_ifs <;> simp
  have hM : (l • (1 : Matrix (Fin p) (Fin p) ℚ) - A).map ((↑) : ℚ → ℝ)
      = (l : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ) - A.map ((↑) : ℚ → ℝ) := by
    ext i j; simp [Matrix.one_apply]; split_ifs <;> simp
  have cdet : ∀ {m : Type} [Fintype m] [DecidableEq m] (N : Matrix m m ℚ), ((N.det : ℚ) : ℝ) = (N.map ((↑) : ℚ → ℝ)).det :=
    fun N => (Rat.castHom ℝ).map_det N
  have cadj : ∀ i j, (((l • (1 : Matrix (Fin p) (Fin p) ℚ) - A).adjugate i j : ℚ) : ℝ)
      = ((l : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ) - A.map ((↑) : ℚ → ℝ)).adjugate i j := by
    intro i j
    rw [← hM]
    exact congrFun (congrFun (RingHom.map_adjugate (Rat.castHom ℝ) _) i) j
  rw [cdet, hL, key]
  push_cast
  have hM' : ((l • (1 : Matrix (Fin p) (Fin p) ℚ) - A).map fun x => (x : ℝ)) = _ := hM
  rw [hM']
  simp [qn, dotProduct, Matrix.mulVec, cadj]

end generic

section norm

open scoped Matrix.Norms.L2Operator

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Criterion for the `ℓ²` operator norm via squared sums. -/
theorem l2_norm_le_of_sq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ x : n → ℝ, ∑ i, (M *ᵥ x) i ^ 2 ≤ c ^ 2 * ∑ j, x j ^ 2) : ‖M‖ ≤ c := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp
  rw [← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg c)]
  exact Real.sqrt_le_sqrt (h _)

theorem sq_sum_mulVec_le (A : Matrix ι ι ℝ) (u : ι → ℝ) :
    ∑ i, (A *ᵥ u) i ^ 2 ≤ ‖A‖ ^ 2 * ∑ j, u j ^ 2 := by
  have h := l2_opNorm_mulVec A (WithLp.toLp 2 u)
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq] at h
  simp at h
  have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
  rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), mul_pow,
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)] at h2
  exact h2

theorem sq_sum_le_card (v : κ → ℝ) : (∑ j, v j) ^ 2 ≤ Fintype.card κ * ∑ j, v j ^ 2 := by
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) v
  simpa [Finset.card_univ] using this

theorem norm_diagBlock_le (A : Matrix ι ι ℝ) :
    ‖(fromBlocks A 0 0 0 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ)‖ ≤ ‖A‖ := by
  refine l2_norm_le_of_sq _ _ (norm_nonneg _) fun x => ?_
  rw [fromBlocks_mulVec]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mulVec, add_zero,
    Pi.zero_apply]
  have h1 := sq_sum_mulVec_le A (x ∘ Sum.inl)
  have h2 : 0 ≤ ‖A‖ ^ 2 * ∑ j : κ, x (Sum.inr j) ^ 2 :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ => sq_nonneg _)
  simp only [Function.comp] at h1
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
    add_zero]
  nlinarith

theorem norm_offBlock_le :
    ‖(fromBlocks 0 (Jm ι κ) (Jm ι κ)ᵀ 0 : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ)‖
      ≤ Real.sqrt (Fintype.card ι * Fintype.card κ) := by
  refine l2_norm_le_of_sq _ _ (Real.sqrt_nonneg _) fun x => ?_
  rw [Real.sq_sqrt (by positivity), fromBlocks_mulVec]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mulVec, zero_add, add_zero]
  have hJ : ∀ v : κ → ℝ, ∀ i : ι, (Jm ι κ *ᵥ v) i = ∑ j, v j := by
    intro v i; simp [Jm, Matrix.mulVec, dotProduct]
  have hJt : ∀ u : ι → ℝ, ∀ j : κ, ((Jm ι κ)ᵀ *ᵥ u) j = ∑ i, u i := by
    intro u j; simp [Jm, Matrix.mulVec, dotProduct]
  simp only [hJ, hJt, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have c1 := sq_sum_le_card (fun j : κ => x (Sum.inr j))
  have c2 := sq_sum_le_card (fun i : ι => x (Sum.inl i))
  have p1 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have p2 : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  simp only [Function.comp_def]
  nlinarith [mul_le_mul_of_nonneg_left c1 p1, mul_le_mul_of_nonneg_left c2 p2]

/-- **Prop. (adjacency norm bound), one step**: `‖A_{n+1}‖ ≤ ‖A_n‖ + √(F_n F_{n−1})`
(`ℓ²` operator norm; `|ι| = F_n`, `|κ| = F_{n−1}`). -/
theorem norm_nextM_le (A : Matrix ι ι ℝ) :
    ‖nextM A κ‖ ≤ ‖A‖ + Real.sqrt (Fintype.card ι * Fintype.card κ) := by
  have e : nextM A κ = fromBlocks A 0 0 0 + fromBlocks 0 (Jm ι κ) (Jm ι κ)ᵀ 0 := by
    rw [fromBlocks_add]; simp [nextM]
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add (norm_diagBlock_le A) norm_offBlock_le)

end norm

/-! ## The Fibonacci hierarchy -/

/-- Vertex type of level `n = k+1`: `T 0 = Fin 3` (`F₁ = 3`), `T (k+1) = T k ⊕ Fin F_{k}` with
`F_{n-1} = fib (k+3)` new vertices (so `F_0 = 2`, `F_1 = 3`, `F_2 = 5`, …). -/
def T : ℕ → Type
  | 0 => Fin 3
  | k + 1 => T k ⊕ Fin (Nat.fib (k + 3))

instance instFintypeT : (k : ℕ) → Fintype (T k)
  | 0 => inferInstanceAs (Fintype (Fin 3))
  | k + 1 => letI := instFintypeT k; inferInstanceAs (Fintype (T k ⊕ Fin (Nat.fib (k + 3))))

instance instDecEqT : (k : ℕ) → DecidableEq (T k)
  | 0 => inferInstanceAs (DecidableEq (Fin 3))
  | k + 1 => letI := instDecEqT k; inferInstanceAs (DecidableEq (T k ⊕ Fin (Nat.fib (k + 3))))

/-- `|T k| = F_{k+1} = fib (k+4)`. -/
theorem card_T (k : ℕ) : Fintype.card (T k) = Nat.fib (k + 4) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show Fintype.card (T k ⊕ Fin (Nat.fib (k + 3))) = _
    rw [Fintype.card_sum, ih, Fintype.card_fin, add_comm, ← Nat.fib_add_two]

/-- Maximally coupled hierarchy `A_{n+1} = [[A_n, 1 1ᵀ],[1 1ᵀ, 0]]` from any base `A₁`. -/
def Ahier (A₁ : Matrix (Fin 3) (Fin 3) ℝ) : (k : ℕ) → Matrix (T k) (T k) ℝ
  | 0 => A₁
  | k + 1 => nextM (Ahier A₁ k) (Fin (Nat.fib (k + 3)))

theorem fib_pos3 (k : ℕ) : 0 < Fintype.card (Fin (Nat.fib (k + 3))) := by
  rw [Fintype.card_fin]; exact Nat.fib_pos.2 (by omega)

/-- Eq. (17) on the hierarchy, as a polynomial identity: with `F_{n−1} = fib (k+3)`. -/
theorem hier_charpoly (A₁ : Matrix (Fin 3) (Fin 3) ℝ) (k : ℕ) :
    (Ahier A₁ (k + 1)).charpoly =
      X ^ (Nat.fib (k + 3) - 1) *
        (X * (Ahier A₁ k).charpoly - C (Nat.fib (k + 3) : ℝ) * qpoly (Ahier A₁ k)) := by
  have := charpoly_next (Ahier A₁ k) (fib_pos3 k)
  rw [Fintype.card_fin] at this
  exact this

/-- Zero-mode multiplicity bound on the hierarchy: `mult₀ χ_{n+1} ≥ F_{n−1} − 1`. -/
theorem hier_zero_mode (A₁ : Matrix (Fin 3) (Fin 3) ℝ) (k : ℕ) :
    Nat.fib (k + 3) - 1 ≤ (Ahier A₁ (k + 1)).charpoly.rootMultiplicity 0 := by
  have := zero_mode_multiplicity (Ahier A₁ k) (fib_pos3 k)
  rw [Fintype.card_fin] at this
  exact this

section hnorm

open scoped Matrix.Norms.L2Operator goldenRatio

/-- Eq. (normbound) on the hierarchy: `‖A_{n+1}‖ ≤ ‖A_n‖ + √(F_n F_{n−1})`. -/
theorem hier_norm_step (A₁ : Matrix (Fin 3) (Fin 3) ℝ) (k : ℕ) :
    ‖Ahier A₁ (k + 1)‖ ≤ ‖Ahier A₁ k‖ + Real.sqrt (Nat.fib (k + 4) * Nat.fib (k + 3)) := by
  have := norm_nextM_le (κ := Fin (Nat.fib (k + 3))) (Ahier A₁ k)
  rw [card_T, Fintype.card_fin] at this
  exact this

theorem fib_le_goldenRatio_pow (n : ℕ) : (Nat.fib n : ℝ) ≤ φ ^ n := by
  rcases n with _ | m
  · simp
  · have h := Real.goldenRatio_mul_fib_succ_add_fib m
    have h1 : (Nat.fib (m + 1) : ℝ) ≤ φ * Nat.fib (m + 1) :=
      le_mul_of_one_le_left (Nat.cast_nonneg _) Real.one_lt_goldenRatio.le
    have h2 : (0 : ℝ) ≤ Nat.fib m := Nat.cast_nonneg _
    linarith

theorem sum_fib_le (k : ℕ) : ∑ i ∈ Finset.range k, Nat.fib (i + 4) ≤ Nat.fib (k + 5) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : Nat.fib (k + 1 + 5) = Nat.fib (k + 4) + Nat.fib (k + 5) := Nat.fib_add_two
    rw [Finset.sum_range_succ, e]
    omega

theorem hier_norm_le_sum (A₁ : Matrix (Fin 3) (Fin 3) ℝ) (k : ℕ) :
    ‖Ahier A₁ k‖ ≤ ‖A₁‖ + ∑ i ∈ Finset.range k, (Nat.fib (i + 4) : ℝ) := by
  induction k with
  | zero => simp only [Finset.range_zero, Finset.sum_empty, add_zero]; exact le_of_eq rfl
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hs : Real.sqrt (Nat.fib (k + 4) * Nat.fib (k + 3)) ≤ Nat.fib (k + 4) := by
      have hm : (Nat.fib (k + 3) : ℝ) ≤ Nat.fib (k + 4) := by exact_mod_cast Nat.fib_mono (by omega)
      calc Real.sqrt (Nat.fib (k + 4) * Nat.fib (k + 3))
          ≤ Real.sqrt (Nat.fib (k + 4) * Nat.fib (k + 4)) :=
            Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _))
        _ = Nat.fib (k + 4) := Real.sqrt_mul_self (Nat.cast_nonneg _)
    linarith [hier_norm_step A₁ k]

/-- **Eq. (normasymp)**: `‖A_n‖ = O(φⁿ)`, explicitly `‖A_{k+1}‖ ≤ (‖A₁‖ + φ⁵) φ^k`. -/
theorem hier_norm_bigO (A₁ : Matrix (Fin 3) (Fin 3) ℝ) (k : ℕ) :
    ‖Ahier A₁ k‖ ≤ (‖A₁‖ + φ ^ 5) * φ ^ k := by
  have h1 := hier_norm_le_sum A₁ k
  have h2 : (∑ i ∈ Finset.range k, (Nat.fib (i + 4) : ℝ)) ≤ Nat.fib (k + 5) := by
    exact_mod_cast sum_fib_le k
  have h3 := fib_le_goldenRatio_pow (k + 5)
  have hp : 1 ≤ φ ^ k := one_le_pow₀ Real.one_lt_goldenRatio.le
  have hA : ‖A₁‖ ≤ ‖A₁‖ * φ ^ k := le_mul_of_one_le_right (norm_nonneg _) hp
  rw [pow_add] at h3
  nlinarith

end hnorm

end APEX.Archive.W038b

