import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# FBS3R-W038 (2026-04-21, *Hierarchical Bethe-Type States on Fibonacci Graphs over S³*)

Audit claim `FBS3R-W038#2` (status OPEN). Original audit text: «Рекурсия характеристического
многочлена через дополнение Шура; резольвентное уравнение; оценки нормы.»
Paper, Thm 3 (maximally coupled hierarchy `B_n = 1_n 1_{n−1}^T`, `A_{n+1} = [[A_n, B_n],[B_nᵀ, 0]]`,
`M_n(λ) = λI − A_n`, `χ_n = det M_n`, `q_n = 1ᵀ adj(M_n) 1`):
`χ_{n+1}(λ) = λ^{F_{n−1}−1} [λ χ_n(λ) − F_{n−1} q_n(λ)]` (eq. 17), for all `λ`.

## Proved (`charpoly_recursion`)
For any real `p × p` matrix `A` and any `q ≥ 1` (here `p = F_n`, `q = F_{n−1}`), with
`A' = fromBlocks A J Jᵀ 0`, `J` the all-ones `p × q` matrix:
`det(λI − A') = λ^{q−1} (λ det(λI − A) − q · 1ᵀ adj(λI − A) 1)` **for every real `λ`**
(first for `λ ≠ 0` with `λI − A` invertible via the Schur complement and the matrix
determinant lemma, then everywhere by continuity and density).
Not formalised: the resolvent equation and the norm bounds of the same audit claim.
-/

namespace APEX.Archive.W038

open Matrix

variable {p q : ℕ}

/-- All-ones block. -/
def J (p q : ℕ) : Matrix (Fin p) (Fin q) ℝ := Matrix.of fun _ _ => 1

/-- The maximally coupled next level `A_{n+1}`. -/
def next (A : Matrix (Fin p) (Fin p) ℝ) (q : ℕ) : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ :=
  fromBlocks A (J p q) (J p q)ᵀ 0

/-- `1ᵀ adj(M) 1`. -/
noncomputable def qn (M : Matrix (Fin p) (Fin p) ℝ) : ℝ := (fun _ => (1 : ℝ)) ⬝ᵥ (adjugate M *ᵥ fun _ => 1)

theorem JJt : J p q * (J p q)ᵀ = replicateCol Unit (fun _ : Fin p => (q : ℝ)) * replicateRow Unit (fun _ : Fin p => (1 : ℝ)) := by
  ext i j; simp [J, Matrix.mul_apply]

theorem sub_next (A : Matrix (Fin p) (Fin p) ℝ) (l : ℝ) :
    l • (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) - next A q
      = fromBlocks (l • 1 - A) (-J p q) (-(J p q)ᵀ) (l • 1) := by
  ext (i | i) (j | j) <;> simp [next, J, Matrix.one_apply, Matrix.sub_apply]

theorem recursion_generic (A : Matrix (Fin p) (Fin p) ℝ) (hq : 1 ≤ q) (l : ℝ) (hl : l ≠ 0)
    (hM : (l • 1 - A).det ≠ 0) :
    (l • (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) - next A q).det
      = l ^ (q - 1) * (l * (l • 1 - A).det - q * qn (l • 1 - A)) := by
  set M := l • (1 : Matrix (Fin p) (Fin p) ℝ) - A
  let _ : Invertible (l • (1 : Matrix (Fin q) (Fin q) ℝ)) :=
    ⟨l⁻¹ • 1, by rw [smul_mul_smul_comm, inv_mul_cancel₀ hl, one_mul, one_smul],
      by rw [smul_mul_smul_comm, mul_inv_cancel₀ hl, one_mul, one_smul]⟩
  rw [sub_next, det_fromBlocks₂₂]
  have hinv : ⅟(l • (1 : Matrix (Fin q) (Fin q) ℝ)) = l⁻¹ • 1 := rfl
  rw [hinv]
  have e1 : M - -J p q * (l⁻¹ • (1 : Matrix (Fin q) (Fin q) ℝ)) * -(J p q)ᵀ
      = M + replicateCol Unit (fun _ : Fin p => -(q : ℝ) / l) * replicateRow Unit (fun _ : Fin p => (1 : ℝ)) := by
    ext i j
    simp [Matrix.mul_apply, J, sub_eq_add_neg, div_eq_mul_inv]
  rw [e1, det_add_replicateCol_mul_replicateRow (isUnit_iff_ne_zero.mpr hM)]
  have h11 : ∀ (v u : Fin p → ℝ), (1 + replicateRow Unit v * M⁻¹ * replicateCol Unit u).det
      = 1 + v ⬝ᵥ (M⁻¹ *ᵥ u) := by
    intro v u
    rw [Matrix.det_unique]
    simp [Matrix.mul_apply, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]; simp only [mul_assoc]
  rw [h11, det_smul, det_one, mul_one, Fintype.card_fin, inv_def, Ring.inverse_eq_inv']
  unfold qn
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hv : (fun _ : Fin p => -(q : ℝ) / l) = (-(q : ℝ) / l) • (fun _ : Fin p => (1 : ℝ)) := by
    funext i; simp
  rw [hv, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  simp only [Nat.add_sub_cancel, pow_succ]
  push_cast
  field_simp
  ring

theorem det_smul_sub_eq_eval (A : Matrix (Fin p) (Fin p) ℝ) (l : ℝ) :
    (l • (1 : Matrix (Fin p) (Fin p) ℝ) - A).det = A.charpoly.eval l := by
  rw [Matrix.eval_charpoly]
  congr 1
  ext i j; simp [Matrix.scalar_apply, Matrix.one_apply, Matrix.diagonal_apply]

theorem continuous_qn (A : Matrix (Fin p) (Fin p) ℝ) :
    Continuous fun l : ℝ => qn (l • (1 : Matrix (Fin p) (Fin p) ℝ) - A) := by
  have hM : Continuous fun l : ℝ => l • (1 : Matrix (Fin p) (Fin p) ℝ) - A :=
    (continuous_id.smul continuous_const).sub continuous_const
  have hadj := hM.matrix_adjugate
  simp only [qn, dotProduct, Matrix.mulVec, one_mul, mul_one]
  refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
  exact (continuous_apply j).comp ((continuous_apply i).comp hadj)

/-- **W038 Thm 3 (eq. 17), for every real `λ`.** -/
theorem charpoly_recursion (A : Matrix (Fin p) (Fin p) ℝ) (hq : 1 ≤ q) (l : ℝ) :
    (l • (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) - next A q).det
      = l ^ (q - 1) * (l * (l • 1 - A).det - q * qn (l • 1 - A)) := by
  set bad : Set ℝ := {0} ∪ {x | A.charpoly.IsRoot x} with hbad
  have hfin : bad.Finite :=
    (Set.finite_singleton 0).union (Polynomial.finite_setOfPred_isRoot (A.charpoly_monic.ne_zero))
  have hdense : Dense badᶜ := hfin.countable.dense_compl ℝ
  have hf : Continuous fun l : ℝ =>
      (l • (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) - next A q).det :=
    ((continuous_id.smul continuous_const).sub continuous_const).matrix_det
  have hdetc : Continuous fun l : ℝ => (l • (1 : Matrix (Fin p) (Fin p) ℝ) - A).det :=
    ((continuous_id.smul continuous_const).sub continuous_const).matrix_det
  have hg : Continuous fun l : ℝ =>
      l ^ (q - 1) * (l * (l • (1 : Matrix (Fin p) (Fin p) ℝ) - A).det - q * qn (l • 1 - A)) :=
    (continuous_pow _).mul ((continuous_id.mul hdetc).sub (continuous_const.mul (continuous_qn A)))
  have := Continuous.ext_on hdense hf hg (fun x hx => by
    simp only [hbad, Set.mem_compl_iff, Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      not_or, Polynomial.IsRoot.def] at hx
    refine recursion_generic A hq x hx.1 ?_
    rw [det_smul_sub_eq_eval]; exact hx.2)
  exact congrFun this l

end APEX.Archive.W038

