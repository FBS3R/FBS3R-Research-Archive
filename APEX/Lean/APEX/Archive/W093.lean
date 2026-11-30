import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# FBS3R-W093 (2026-10-15, *Meta-Causal: The Geometry of Predictive Memory and the Limits of
Reconstructibility*)

Audit claim `FBS3R-W093#2` (status OPEN). Original audit text:
«Разделение линейной, неотрицательной и квантовой памяти: Thm 6 (предсказательный ранг 2 и
классическая контрмодель), Thm 8 (четырёхвременное препятствие для двух классических скрытых
состояний), Thm 9 (пятивременной ганкелев сертификат).»

## Proved
* **Thm 6** (`thm6_return_amplitude`, `thm6_markov`, `thm6_hankel`): for `c_t = (1+λ^t)/2`,
  `det [[c₀,c₁],[c₁,c₂]] = (1−λ)²/4`, every `3×3` Hankel block `[c_{s+i+j}]` is singular
  (so the infinite Hankel rank is ≤ 2, and = 2 for `λ ≠ 1`), and `c_t = (M_λ^t)₀₀` for the
  two-state Markov matrix `M_λ = ½[[1+λ,1−λ],[1−λ,1+λ]]`.
* **Thm 8** (`thm8_qubit`, `thm8_classical`): for `f_k = (1 − ρ^k cos(kθ))/2`,
  `J(f) = (f₂−f₁)² − (f₁−f₀)(f₃−f₂) = ρ² sin²θ (1+ρ²−2ρ cos θ)/4`, which is `> 0` for
  `0 < ρ`, `0 < θ < π`; and `J(g) = 0` for every `g_k = u ⬝ M^k v` with a real `2×2` matrix
  `M` having eigenvalue `1` (`det (M − 1) = 0`), in particular every stochastic `M`
  (`stochastic_has_eigenvalue_one`), with arbitrary preparation `v` and effect `u`.
* **Thm 9** (`thm9_qubit`, `thm9_classical`): `−det [f_{i+j}]_{i,j<3} = ρ² sin²θ (1+ρ²−2ρcosθ)²/8
  = ((1+ρ²−2ρcosθ)/2)·J(f) > 0`, and `det [g_{s+i+j}] = 0` for every `2×2` linear model
  `g_k = u ⬝ M^k v` (no stochasticity needed, Cayley–Hamilton).
* **Hankel rank exactly 3** (`f_rec`, `hankel_rank_le_three`, `hankel_rank_eq_three`): `f` obeys
  the order-3 recurrence with characteristic polynomial `(X − 1)(X² − 2ρcosθ X + ρ²)`, so every
  `n×n` Hankel section `[f_{i+j}]_{i,j<n}` has rank `≤ 3`, and rank exactly `3` for `n ≥ 3`
  (`0 < ρ`, `0 < θ < π`): the infinite Hankel matrix of `f` has rank 3.
* **Explicit obstructions** (`five_time_obstruction`, `four_time_obstruction`): no two-state
  linear model `g_k = u ⬝ M^k v` (any real `2×2` `M`, any `u, v`) agrees with `f` at the five
  times `k = 0,…,4`; no such model with `M` having eigenvalue `1` (e.g. stochastic) agrees at the
  four times `k = 0,…,3`.
Not formalised: Cor. 10–11.
-/

namespace APEX.Archive.W093

open Matrix Real

/-! ### Thm 6 -/

noncomputable def c (l : ℝ) (t : ℕ) : ℝ := (1 + l ^ t) / 2

noncomputable def Ml (l : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 + l) / 2, (1 - l) / 2; (1 - l) / 2, (1 + l) / 2]

theorem Ml_pow (l : ℝ) (t : ℕ) :
    Ml l ^ t = !![(1 + l ^ t) / 2, (1 - l ^ t) / 2; (1 - l ^ t) / 2, (1 + l ^ t) / 2] := by
  induction t with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ t ih =>
    rw [pow_succ, ih]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Ml, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- `c_t` is the return probability `(M_λ^t)₀₀` of the classical two-state chain. -/
theorem thm6_markov (l : ℝ) (t : ℕ) : c l t = (Ml l ^ t) 0 0 := by
  rw [Ml_pow]; simp [c]

theorem thm6_return_amplitude (l : ℝ) :
    (!![c l 0, c l 1; c l 1, c l 2]).det = (1 - l) ^ 2 / 4 := by
  simp [c, Matrix.det_fin_two]; ring

theorem thm6_hankel (l : ℝ) (s : ℕ) :
    (Matrix.of fun i j : Fin 3 => c l (s + i + j)).det = 0 := by
  simp [Matrix.det_fin_three, c, pow_add, pow_succ]; ring

/-! ### Two-state linear models: Cayley–Hamilton -/

theorem cayley_hamilton_two (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M * M = M.trace • M - M.det • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two, Matrix.trace_fin_two] <;> ring

/-- Response of a two-state linear model. -/
def g (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : Fin 2 → ℝ) (k : ℕ) : ℝ := u ⬝ᵥ ((M ^ k) *ᵥ v)

theorem g_rec (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : Fin 2 → ℝ) (k : ℕ) :
    g M u v (k + 2) = M.trace * g M u v (k + 1) - M.det * g M u v k := by
  have : M ^ (k + 2) = M.trace • M ^ (k + 1) - M.det • M ^ k := by
    rw [pow_add, pow_two, cayley_hamilton_two, pow_succ, Matrix.mul_sub, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.mul_one]
  simp only [g, this, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul]

/-- Thm 9, classical half: every `3×3` Hankel block of a two-state linear response is singular. -/
theorem thm9_classical (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : Fin 2 → ℝ) (s : ℕ) :
    (Matrix.of fun i j : Fin 3 => g M u v (s + i + j)).det = 0 := by
  have r0 : g M u v (s + 2) = _ := g_rec M u v s
  have r1 : g M u v (s + 3) = M.trace * g M u v (s + 2) - M.det * g M u v (s + 1) :=
    g_rec M u v (s + 1)
  have r2 : g M u v (s + 4) = M.trace * g M u v (s + 3) - M.det * g M u v (s + 2) :=
    g_rec M u v (s + 2)
  simp only [Matrix.det_fin_three, Matrix.of_apply, Fin.isValue, Fin.val_zero, Fin.val_one,
    Fin.val_two, add_zero]
  ring_nf
  ring_nf at r0 r1 r2
  rw [r2, r1, r0]; ring

/-- A row-stochastic `2×2` matrix has eigenvalue `1`. -/
theorem stochastic_has_eigenvalue_one (M : Matrix (Fin 2) (Fin 2) ℝ)
    (hrow : ∀ i, ∑ j, M i j = 1) : (M - 1).det = 0 := by
  have h0 := hrow 0; have h1 := hrow 1
  simp [Fin.sum_univ_two] at h0 h1
  simp [Matrix.det_fin_two]
  linear_combination (M 1 1 - 1) * h0 - M 0 1 * h1

/-- Thm 8, classical half: `J(g) = 0` whenever `M` has eigenvalue `1`. -/
theorem thm8_classical (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : Fin 2 → ℝ)
    (h1 : (M - 1).det = 0) :
    (g M u v 2 - g M u v 1) ^ 2 - (g M u v 1 - g M u v 0) * (g M u v 3 - g M u v 2) = 0 := by
  have hdet : M.det = M.trace - 1 := by
    simp [Matrix.det_fin_two, Matrix.trace_fin_two] at h1 ⊢; linear_combination h1
  have r0 := g_rec M u v 0
  have r1 := g_rec M u v 1
  simp only [zero_add] at r0
  rw [r1, r0, hdet]; ring

/-! ### Qubit response -/

noncomputable def f (ρ θ : ℝ) (k : ℕ) : ℝ := (1 - ρ ^ k * Real.cos (k * θ)) / 2

theorem f_vals (ρ θ : ℝ) :
    f ρ θ 0 = 0 ∧ f ρ θ 1 = (1 - ρ * cos θ) / 2 ∧
    f ρ θ 2 = (1 - ρ ^ 2 * (2 * cos θ ^ 2 - 1)) / 2 ∧
    f ρ θ 3 = (1 - ρ ^ 3 * (4 * cos θ ^ 3 - 3 * cos θ)) / 2 ∧
    f ρ θ 4 = (1 - ρ ^ 4 * (8 * cos θ ^ 4 - 8 * cos θ ^ 2 + 1)) / 2 := by
  refine ⟨by simp [f], by simp [f], ?_, ?_, ?_⟩
  · simp only [f]; push_cast; rw [Real.cos_two_mul]
  · simp only [f]; push_cast; rw [Real.cos_three_mul]
  · simp only [f]; push_cast
    rw [show (4 : ℝ) * θ = 2 * (2 * θ) by ring, Real.cos_two_mul, Real.cos_two_mul]; ring

theorem key_pos (ρ θ : ℝ) (hρ : 0 < ρ) (hθ : 0 < θ ∧ θ < π) :
    0 < ρ ^ 2 * Real.sin θ ^ 2 ∧ 0 < 1 + ρ ^ 2 - 2 * ρ * Real.cos θ := by
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  refine ⟨by positivity, ?_⟩
  have hc : Real.cos θ < 1 := by
    have h := Real.sin_sq_add_cos_sq θ
    have hc1 := Real.cos_le_one θ
    rcases lt_or_eq_of_le hc1 with h' | h'
    · exact h'
    · rw [h'] at h; nlinarith
  nlinarith [sq_nonneg (ρ - 1), sq_nonneg (ρ - Real.cos θ), Real.sin_sq_add_cos_sq θ]

/-- **Thm 8 (qubit half).** -/
theorem thm8_qubit (ρ θ : ℝ) (hρ : 0 < ρ) (hθ : 0 < θ ∧ θ < π) :
    (f ρ θ 2 - f ρ θ 1) ^ 2 - (f ρ θ 1 - f ρ θ 0) * (f ρ θ 3 - f ρ θ 2)
      = ρ ^ 2 * Real.sin θ ^ 2 / 4 * (1 + ρ ^ 2 - 2 * ρ * Real.cos θ) ∧
    0 < (f ρ θ 2 - f ρ θ 1) ^ 2 - (f ρ θ 1 - f ρ θ 0) * (f ρ θ 3 - f ρ θ 2) := by
  obtain ⟨_, h1, h2, h3, -⟩ := f_vals ρ θ
  have e : (f ρ θ 2 - f ρ θ 1) ^ 2 - (f ρ θ 1 - f ρ θ 0) * (f ρ θ 3 - f ρ θ 2)
      = ρ ^ 2 * Real.sin θ ^ 2 / 4 * (1 + ρ ^ 2 - 2 * ρ * Real.cos θ) := by
    have f0 : f ρ θ 0 = 0 := by simp [f]
    rw [f0, h1, h2, h3, Real.sin_sq]; ring
  obtain ⟨p1, p2⟩ := key_pos ρ θ hρ hθ
  exact ⟨e, by rw [e]; positivity⟩

/-- **Thm 9 (qubit half).** -/
theorem thm9_qubit (ρ θ : ℝ) (hρ : 0 < ρ) (hθ : 0 < θ ∧ θ < π) :
    -(Matrix.of fun i j : Fin 3 => f ρ θ (i + j)).det
      = ρ ^ 2 * Real.sin θ ^ 2 / 8 * (1 + ρ ^ 2 - 2 * ρ * Real.cos θ) ^ 2 ∧
    -(Matrix.of fun i j : Fin 3 => f ρ θ (i + j)).det
      = (1 + ρ ^ 2 - 2 * ρ * Real.cos θ) / 2 *
        ((f ρ θ 2 - f ρ θ 1) ^ 2 - (f ρ θ 1 - f ρ θ 0) * (f ρ θ 3 - f ρ θ 2)) ∧
    0 < -(Matrix.of fun i j : Fin 3 => f ρ θ (i + j)).det := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := f_vals ρ θ
  have e : -(Matrix.of fun i j : Fin 3 => f ρ θ (i + j)).det
      = ρ ^ 2 * Real.sin θ ^ 2 / 8 * (1 + ρ ^ 2 - 2 * ρ * Real.cos θ) ^ 2 := by
    simp only [Matrix.det_fin_three, Matrix.of_apply, Fin.isValue, Fin.val_zero, Fin.val_one,
      Fin.val_two]
    norm_num
    rw [h0, h1, h2, h3, h4, Real.sin_sq]; ring
  obtain ⟨p1, p2⟩ := key_pos ρ θ hρ hθ
  refine ⟨e, ?_, by rw [e]; positivity⟩
  rw [e, (thm8_qubit ρ θ hρ hθ).1]; ring

/-! ### Exact Hankel rank 3 -/

/-- Oscillating part `G_k = ρ^k cos(kθ)`, so that `f_k = (1 − G_k)/2`. -/
noncomputable def G (ρ θ : ℝ) (k : ℕ) : ℝ := ρ ^ k * Real.cos (k * θ)

theorem f_eq_G (ρ θ : ℝ) (k : ℕ) : f ρ θ k = (1 - G ρ θ k) / 2 := rfl

theorem G_rec (ρ θ : ℝ) (k : ℕ) :
    G ρ θ (k + 2) = 2 * ρ * Real.cos θ * G ρ θ (k + 1) - ρ ^ 2 * G ρ θ k := by
  unfold G
  have e1 : ((k + 2 : ℕ) : ℝ) * θ = ((k : ℝ) + 1) * θ + θ := by push_cast; ring
  have e3 : ((k + 1 : ℕ) : ℝ) * θ = ((k : ℝ) + 1) * θ := by push_cast; ring
  have e2 : (k : ℝ) * θ = ((k : ℝ) + 1) * θ - θ := by ring
  rw [e1, e3, e2, Real.cos_add, Real.cos_sub]; ring

/-- Order-3 recurrence, characteristic polynomial `(X − 1)(X² − 2ρ cosθ X + ρ²)`. -/
theorem f_rec (ρ θ : ℝ) (k : ℕ) :
    f ρ θ (k + 3) = (1 + 2 * ρ * Real.cos θ) * f ρ θ (k + 2)
      - (2 * ρ * Real.cos θ + ρ ^ 2) * f ρ θ (k + 1) + ρ ^ 2 * f ρ θ k := by
  have h0 := G_rec ρ θ k
  have h1 : G ρ θ (k + 3) = 2 * ρ * Real.cos θ * G ρ θ (k + 2) - ρ ^ 2 * G ρ θ (k + 1) :=
    G_rec ρ θ (k + 1)
  rw [f_eq_G, f_eq_G, f_eq_G, f_eq_G]
  linear_combination (-1 / 2 : ℝ) * h1 + (1 / 2 : ℝ) * h0

/-- The `n×n` Hankel section of `f`. -/
noncomputable def H (ρ θ : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => f ρ θ ((i : ℕ) + (j : ℕ))

/-- Shifted column vectors `(f_{i+m})_{i<n}`. -/
noncomputable def colv (ρ θ : ℝ) (n m : ℕ) : Fin n → ℝ := fun i => f ρ θ ((i : ℕ) + m)

theorem colv_rec (ρ θ : ℝ) (n m : ℕ) :
    colv ρ θ n (m + 3) = (1 + 2 * ρ * Real.cos θ) • colv ρ θ n (m + 2)
      - (2 * ρ * Real.cos θ + ρ ^ 2) • colv ρ θ n (m + 1) + ρ ^ 2 • colv ρ θ n m := by
  funext i
  simp only [colv, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have := f_rec ρ θ ((i : ℕ) + m)
  rw [show (i : ℕ) + (m + 3) = (i : ℕ) + m + 3 by omega,
    show (i : ℕ) + (m + 2) = (i : ℕ) + m + 2 by omega,
    show (i : ℕ) + (m + 1) = (i : ℕ) + m + 1 by omega]
  exact this

/-- The span of the first three columns. -/
noncomputable def W3 (ρ θ : ℝ) (n : ℕ) : Submodule ℝ (Fin n → ℝ) :=
  Submodule.span ℝ (Set.range ![colv ρ θ n 0, colv ρ θ n 1, colv ρ θ n 2])

theorem colv_mem (ρ θ : ℝ) (n : ℕ) : ∀ m, colv ρ θ n m ∈ W3 ρ θ n := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    match m with
    | 0 => exact Submodule.subset_span ⟨0, rfl⟩
    | 1 => exact Submodule.subset_span ⟨1, rfl⟩
    | 2 => exact Submodule.subset_span ⟨2, rfl⟩
    | m + 3 =>
      rw [colv_rec]
      refine Submodule.add_mem _ (Submodule.sub_mem _ ?_ ?_) ?_
      · exact Submodule.smul_mem _ _ (ih (m + 2) (by omega))
      · exact Submodule.smul_mem _ _ (ih (m + 1) (by omega))
      · exact Submodule.smul_mem _ _ (ih m (by omega))

theorem H_transpose (ρ θ : ℝ) (n : ℕ) (j : Fin n) : (H ρ θ n)ᵀ j = colv ρ θ n j := by
  funext i; simp [H, colv, Matrix.transpose_apply, Nat.add_comm]

/-- Every Hankel section of `f` has rank at most `3`. -/
theorem hankel_rank_le_three (ρ θ : ℝ) (n : ℕ) : (H ρ θ n).rank ≤ 3 := by
  rw [Matrix.rank_eq_finrank_span_cols]
  have hle : Submodule.span ℝ (Set.range (H ρ θ n)ᵀ) ≤ W3 ρ θ n := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    rw [H_transpose]; exact colv_mem ρ θ n j
  calc Module.finrank ℝ (Submodule.span ℝ (Set.range (H ρ θ n)ᵀ))
      ≤ Module.finrank ℝ (W3 ρ θ n) := Submodule.finrank_mono hle
    _ ≤ 3 := by
      unfold W3
      exact (finrank_range_le_card (R := ℝ) ![colv ρ θ n 0, colv ρ θ n 1, colv ρ θ n 2]).trans
        (by simp)

/-- For `n ≥ 3` (and `ρ > 0`, `0 < θ < π`) the rank is exactly `3`. -/
theorem hankel_rank_eq_three (ρ θ : ℝ) (hρ : 0 < ρ) (hθ : 0 < θ ∧ θ < π) (n : ℕ) (hn : 3 ≤ n) :
    (H ρ θ n).rank = 3 := by
  apply le_antisymm (hankel_rank_le_three ρ θ n)
  have hdet : (Matrix.of fun i j : Fin 3 => f ρ θ (i + j)).det ≠ 0 := by
    have := (thm9_qubit ρ θ hρ hθ).2.2; intro h; rw [h] at this; simp at this
  have hli : LinearIndependent ℝ ![colv ρ θ n 0, colv ρ θ n 1, colv ρ θ n 2] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have key : (Matrix.of fun i j : Fin 3 => f ρ θ (i + j)) *ᵥ g = 0 := by
      funext i
      have := congrFun hg ⟨i, by omega⟩
      simp only [Fin.sum_univ_three, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Pi.zero_apply] at this
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Pi.zero_apply]
      fin_cases i <;>
        simp [colv] at this ⊢ <;> linarith
    have := Matrix.eq_zero_of_mulVec_eq_zero hdet key
    intro i; exact congrFun this i
  have h3 : Module.finrank ℝ (W3 ρ θ n) = 3 := by
    rw [W3, finrank_span_eq_card hli, Fintype.card_fin]
  have hle : W3 ρ θ n ≤ Submodule.span ℝ (Set.range (H ρ θ n)ᵀ) := by
    rw [W3, Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    apply Submodule.subset_span
    refine ⟨⟨m, by omega⟩, ?_⟩
    rw [H_transpose]
    fin_cases m <;> rfl
  rw [Matrix.rank_eq_finrank_span_cols, ← h3]
  exact Submodule.finrank_mono hle

/-! ### Explicit finite-time obstructions -/

/-- **Five-time obstruction**: no two-state linear model reproduces `f` at `k = 0,…,4`. -/
theorem five_time_obstruction (ρ θ : ℝ) (hρ : 0 < ρ) (hθ : 0 < θ ∧ θ < π)
    (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : Fin 2 → ℝ) : ∃ k < 5, g M u v k ≠ f ρ θ k := by
  by_contra hc
  push Not at hc
  have hm : (Matrix.of fun i j : Fin 3 => g M u v (0 + i + j)) =
      Matrix.of fun i j : Fin 3 => f ρ θ (i + j) := by
    ext i j
    simp only [Matrix.of_apply, zero_add]
    exact hc _ (by omega)
  have h1 := thm9_classical M u v 0
  rw [hm] at h1
  have := (thm9_qubit ρ θ hρ hθ).2.2
  rw [h1] at this; simp at this

/-- **Four-time obstruction**: no two-state model with eigenvalue `1` (e.g. a classical stochastic
hidden Markov model) reproduces `f` at `k = 0,…,3`. -/
theorem four_time_obstruction (ρ θ : ℝ) (hρ : 0 < ρ) (hθ : 0 < θ ∧ θ < π)
    (M : Matrix (Fin 2) (Fin 2) ℝ) (u v : Fin 2 → ℝ) (h1 : (M - 1).det = 0) :
    ∃ k < 4, g M u v k ≠ f ρ θ k := by
  by_contra hc
  push Not at hc
  have e := thm8_classical M u v h1
  rw [hc 0 (by norm_num), hc 1 (by norm_num), hc 2 (by norm_num), hc 3 (by norm_num)] at e
  have := (thm8_qubit ρ θ hρ hθ).2
  linarith

end APEX.Archive.W093


