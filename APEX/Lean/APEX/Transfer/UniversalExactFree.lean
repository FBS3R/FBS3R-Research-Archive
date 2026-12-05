import APEX.Transfer.UniversalExactGirth
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Unconstrained universal automata: exact denominator exponent

Setting of `APEX.Transfer.Universal` with `R` total (`∀ a b, R a b`: every neighbour pair
allowed) and `H` arbitrary.  Then `T0` is the all-ones matrix and
`D = det(1 − z T0) = 1 − s z`, `s = |Q|` (`Dpol_of_total`).

Let `cF j F` (a natural number) be the number of ordered `j`-tuples of non-constant
`H`-admissible cyclic trajectories whose flip sets are pairwise disjoint with union `F`
(defined by the recursion `cF 0 F = [F = ∅]`,
`cF (j+1) F = Σ_{β non-constant, Ok, flips β ⊆ F} cF j (F \ flips β)`).

**Theorem (`E_formula`).**  With `E F = [F = ∅] + Σ_β G β F` and `N ≥ |F|`,
`E F · (1 − s z)^{N+1} = Σ_{j ≤ N} cF j F · z^j (1 − s z)^{N−j}`, i.e.
`E F = Σ_j cF j F · z^j / (1 − s z)^{j+1}`.

**Theorem (`free_chain_exact`).**  Let `k ≥ 1` and let `J` be the largest `j` with
`cF j univ ≠ 0`.  Then `(∑ₙ Tr (chainMat R H n)^k zⁿ) · (1 − s z)^{J+1}` is a polynomial and
`(∑ₙ Tr (chainMat R H n)^k zⁿ) · (1 − s z)^{J}` is **not** a polynomial:
the exact denominator exponent is `J + 1`, the maximal number of active sites plus one.

**Theorem (`free_chain_exact_girth`).**  If moreover `H` has flip girth `g ≥ 1`
(`FlipGirth`) and `cF (k/g) univ ≠ 0`, the exponent is exactly `⌊k/g⌋ + 1`, so the girth law
of `UniversalExactGirth` is sharp whenever such a tiling by `g`-flip trajectories exists.
-/

namespace APEX.Transfer.Universal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset PowerSeries

variable {Q : Type*} [Fintype Q] [DecidableEq Q]
variable (R H : Q → Q → Prop) [DecidableRel R] [DecidableRel H]
variable {k : ℕ}

/-- Number of ordered `j`-tuples of non-constant admissible trajectories with disjoint flip
sets of union `F`. -/
def cF : ℕ → Finset (Fin k) → ℕ
  | 0, F => if F = ∅ then 1 else 0
  | j + 1, F => ∑ β ∈ act Q k, if flips β ⊆ F ∧ Ok H β then cF j (F \ flips β) else 0

/-- `E F = [F = ∅] + Σ_β G β F` (initial weight `1`). -/
noncomputable def E (F : Finset (Fin k)) : PowerSeries ℤ :=
  PowerSeries.C (if F = ∅ then (1 : ℤ) else 0) + ∑ β : Traj Q k, G R H (fun _ => 1) β F

/-- `1 − s z`, `s = |Q|`. -/
noncomputable def Dfree (Q : Type*) [Fintype Q] : PowerSeries ℤ :=
  1 - PowerSeries.C (Fintype.card Q : ℤ) * X

variable {R}

lemma E_rec [NeZero k] (hR : ∀ a b, R a b) (F : Finset (Fin k)) :
    E R H F * Dfree Q = PowerSeries.C (if F = ∅ then (1 : ℤ) else 0) +
      X * ∑ β ∈ act Q k, (if flips β ⊆ F ∧ Ok H β then E R H (F \ flips β) else 0) := by
  have hcompat : ∀ β γ : Traj Q k, Compat R β γ := fun β γ t => hR _ _
  have hG : ∀ β : Traj Q k, G R H (fun _ => 1) β F =
      X * (if flips β ⊆ F ∧ Ok H β then E R H (F \ flips β) else 0) := by
    intro β
    rw [G_rec]
    congr 1
    by_cases h : flips β ⊆ F ∧ Ok H β
    · simp only [h, hcompat, and_self, ↓reduceIte]
      rfl
    · simp only [h, ↓reduceIte]
  have hS : ∑ β : Traj Q k, G R H (fun _ => 1) β F =
      PowerSeries.C (Fintype.card Q : ℤ) * X * E R H F +
        X * ∑ β ∈ act Q k, (if flips β ⊆ F ∧ Ok H β then E R H (F \ flips β) else 0) := by
    rw [sum_congr rfl (fun β _ => hG β), sum_split, ← mul_sum, ← mul_sum]
    have hc : ∀ q : Q, (if flips (cst q : Traj Q k) ⊆ F ∧ Ok H (cst q : Traj Q k) then
        E R H (F \ flips (cst q : Traj Q k)) else 0) = E R H F := by
      intro q
      simp only [flips_cst, empty_subset, ok_cst H q, and_self, ↓reduceIte, sdiff_empty]
    simp only [hc, sum_const, card_univ, nsmul_eq_mul]
    rw [map_natCast]
    ring
  have hE : E R H F = PowerSeries.C (if F = ∅ then (1 : ℤ) else 0) +
      ∑ β : Traj Q k, G R H (fun _ => 1) β F := rfl
  have key : E R H F = PowerSeries.C (if F = ∅ then (1 : ℤ) else 0) +
      (PowerSeries.C (Fintype.card Q : ℤ) * X * E R H F +
        X * ∑ β ∈ act Q k, (if flips β ⊆ F ∧ Ok H β then E R H (F \ flips β) else 0)) := by
    rw [← hS]; exact hE
  rw [Dfree, mul_sub, mul_one]
  nth_rewrite 1 [key]
  ring

lemma act_sum_empty [NeZero k] {M : Type*} [AddCommMonoid M] (f : Traj Q k → M) :
    ∑ β ∈ act Q k, (if flips β ⊆ (∅ : Finset (Fin k)) ∧ Ok H β then f β else 0) = 0 := by
  refine sum_eq_zero (fun β hβ => if_neg ?_)
  rintro ⟨h, -⟩
  have hne := (mem_filter.1 hβ).2
  rw [subset_empty] at h
  exact hne.ne_empty h

/-- **Partial fractions for the free automaton.** -/
theorem E_formula [NeZero k] (hR : ∀ a b, R a b) :
    ∀ (c : ℕ) (F : Finset (Fin k)), F.card = c → ∀ N : ℕ, c ≤ N →
      E R H F * Dfree Q ^ (N + 1) =
        ∑ j ∈ range (N + 1), PowerSeries.C ((cF H j F : ℕ) : ℤ) * X ^ j * Dfree Q ^ (N - j) := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
  intro F hc N hN
  rw [pow_succ', ← mul_assoc, mul_comm (E R H F), mul_comm (Dfree Q), E_rec H hR]
  rcases N with _ | M
  · have hF : F = ∅ := card_eq_zero.1 (by omega)
    subst hF
    rw [act_sum_empty H (fun β => E R H (∅ \ flips β))]
    simp [cF]
  · -- recursive part
    have hrec : ∀ β ∈ act Q k, (if flips β ⊆ F ∧ Ok H β then E R H (F \ flips β) else 0) *
        Dfree Q ^ (M + 1) = ∑ j ∈ range (M + 1),
          PowerSeries.C (((if flips β ⊆ F ∧ Ok H β then cF H j (F \ flips β) else 0 : ℕ)) : ℤ) *
            X ^ j * Dfree Q ^ (M - j) := by
      intro β hβ
      split_ifs with hs
      · have hne := (mem_filter.1 hβ).2
        have hlt : (F \ flips β).card < c := by
          rw [card_sdiff_of_subset hs.1]
          have := card_pos.2 hne
          have := card_le_card hs.1
          omega
        exact ih _ hlt _ rfl M (by
          rw [card_sdiff_of_subset hs.1]; have := card_pos.2 hne; omega)
      · simp
    rw [add_mul, mul_assoc, sum_mul, sum_congr rfl hrec, sum_range_succ' _ (M + 1)]
    rw [add_comm]
    congr 1
    · simp_rw [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl (fun j hj => ?_)
      have hj' : M + 1 - (j + 1) = M - j := by omega
      rw [hj', cF, Nat.cast_sum, map_sum, sum_mul, sum_mul]
      refine sum_congr rfl (fun β _ => ?_)
      rw [pow_succ]
      ring
    · simp only [cF, pow_zero, mul_one, Nat.sub_zero]
      split_ifs <;> simp

/-- `cF j F ≠ 0` forces `g · j ≤ |F|` under flip girth `g`. -/
theorem cF_ne_zero_le {g : ℕ} (hG : FlipGirth H k g) :
    ∀ (j : ℕ) (F : Finset (Fin k)), cF H j F ≠ 0 → g * j ≤ F.card := by
  intro j
  induction j with
  | zero => intro F _; simp
  | succ j ih =>
    intro F h
    obtain ⟨β, hβ, h'⟩ := exists_ne_zero_of_sum_ne_zero h
    split_ifs at h' with hs
    · have h1 := ih _ h'
      have h2 := hG β hs.2 (mem_filter.1 hβ).2
      rw [card_sdiff_of_subset hs.1] at h1
      have := card_le_card hs.1
      rw [Nat.mul_succ]
      omega
    · exact absurd rfl h'

theorem cF_ne_zero_le_card (j : ℕ) (F : Finset (Fin k)) (h : cF H j F ≠ 0) : j ≤ F.card := by
  have hG : FlipGirth H k 1 := fun β _ hne => card_pos.2 hne
  simpa using cF_ne_zero_le H hG j F h

lemma Dfree_ne_zero : Dfree Q ≠ 0 := by
  intro h
  have := congrArg (PowerSeries.constantCoeff) h
  simp [Dfree] at this

lemma coe_Dfree : ((1 - Polynomial.C (Fintype.card Q : ℤ) * Polynomial.X : Polynomial ℤ) :
    PowerSeries ℤ) = Dfree Q := by
  rw [Dfree, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
    Polynomial.coe_X]

/-- The chain series is `E univ`. -/
lemma chain_series_eq_E [NeZero k] :
    PowerSeries.mk (fun n => Matrix.trace (chainMat R H n ^ k)) = E R H (univ : Finset (Fin k)) := by
  rw [chain_series, E, if_neg (univ_nonempty.ne_empty), map_zero, zero_add]

/-- **Exact denominator exponent for unconstrained automata.**  If `J` is the largest `j` with
`cF j univ ≠ 0`, then the chain series times `(1 − s z)^{J+1}` is a polynomial, and times
`(1 − s z)^J` it is not. -/
theorem free_chain_exact (hk : 1 ≤ k) (hR : ∀ a b, R a b) {J : ℕ} (hJ : cF H J (univ : Finset (Fin k)) ≠ 0)
    (hmax : ∀ j, J < j → cF H j (univ : Finset (Fin k)) = 0) :
    (∃ P : Polynomial ℤ, PowerSeries.mk (fun n => Matrix.trace (chainMat R H n ^ k)) *
        Dfree Q ^ (J + 1) = (P : PowerSeries ℤ)) ∧
      ¬ ∃ P : Polynomial ℤ, PowerSeries.mk (fun n => Matrix.trace (chainMat R H n ^ k)) *
        Dfree Q ^ J = (P : PowerSeries ℤ) := by
  have : NeZero k := ⟨by omega⟩
  rw [chain_series_eq_E]
  set D : Polynomial ℤ := 1 - Polynomial.C (Fintype.card Q : ℤ) * Polynomial.X with hD
  have hJk : J ≤ k := by
    have := cF_ne_zero_le_card H J univ hJ
    simpa using this
  -- the explicit numerator
  set P : Polynomial ℤ := ∑ j ∈ range (J + 1),
    Polynomial.C ((cF H j (univ : Finset (Fin k)) : ℕ) : ℤ) * Polynomial.X ^ j * D ^ (J - j) with hP
  have hform := E_formula H hR k (univ : Finset (Fin k))
    (by rw [card_univ, Fintype.card_fin]) k le_rfl
  have hsum : ∑ j ∈ range (k + 1), PowerSeries.C ((cF H j (univ : Finset (Fin k)) : ℕ) : ℤ) *
      X ^ j * Dfree Q ^ (k - j) = Dfree Q ^ (k - J) * (P : PowerSeries ℤ) := by
    have hcoeP : (P : PowerSeries ℤ) = ∑ j ∈ range (J + 1),
        PowerSeries.C ((cF H j (univ : Finset (Fin k)) : ℕ) : ℤ) * X ^ j * Dfree Q ^ (J - j) := by
      rw [hP]
      change Polynomial.coeToPowerSeries.ringHom _ = _
      rw [map_sum]
      refine sum_congr rfl (fun j _ => ?_)
      simp only [map_mul, map_pow, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C,
        Polynomial.coe_X, hD, coe_Dfree]
    rw [hcoeP, mul_sum]
    rw [← sum_range_add_sum_Ico _ (show J + 1 ≤ k + 1 by omega)]
    rw [sum_eq_zero (s := Ico (J + 1) (k + 1)), add_zero]
    · refine sum_congr rfl (fun j hj => ?_)
      have hj := mem_range.1 hj
      rw [show k - j = (k - J) + (J - j) by omega, pow_add]
      ring
    · intro j hj
      rw [hmax j (by simp at hj; omega)]
      simp
  rw [hsum] at hform
  have hEP : E R H (univ : Finset (Fin k)) * Dfree Q ^ (J + 1) = (P : PowerSeries ℤ) := by
    have h2 : Dfree Q ^ (k - J) * (E R H (univ : Finset (Fin k)) * Dfree Q ^ (J + 1)) =
        Dfree Q ^ (k - J) * (P : PowerSeries ℤ) := by
      rw [← hform, show k + 1 = (k - J) + (J + 1) by omega, pow_add]; ring
    exact mul_left_cancel₀ (pow_ne_zero _ Dfree_ne_zero) h2
  refine ⟨⟨P, hEP⟩, ?_⟩
  rintro ⟨P', hP'⟩
  -- `P = P' · D` as polynomials
  have hPP : P = P' * D := by
    apply Polynomial.coe_inj.1
    rw [← hEP, Polynomial.coe_mul, ← hP', hD, coe_Dfree, pow_succ, mul_assoc]
  -- evaluate at `1/s` in `ℚ`
  have hJ1 : 1 ≤ J := by
    by_contra h0
    have : J = 0 := by omega
    subst this
    apply hJ
    simp [cF, univ_nonempty.ne_empty]
  have hs : (Fintype.card Q : ℚ) ≠ 0 := by
    obtain ⟨β, hβ, -⟩ := exists_ne_zero_of_sum_ne_zero (show cF H (J - 1 + 1) univ ≠ 0 by
      rwa [Nat.sub_add_cancel hJ1])
    have : Nonempty Q := ⟨β 0⟩
    exact_mod_cast Fintype.card_ne_zero
  set x : ℚ := 1 / (Fintype.card Q : ℚ)
  have hDx : (D.map (Int.castRingHom ℚ)).eval x = 0 := by
    simp [hD, x]
    field_simp
    ring
  have h1 : (P.map (Int.castRingHom ℚ)).eval x = 0 := by
    rw [hPP, Polynomial.map_mul, Polynomial.eval_mul, hDx, mul_zero]
  have h2 : (P.map (Int.castRingHom ℚ)).eval x = (cF H J (univ : Finset (Fin k)) : ℚ) * x ^ J := by
    rw [hP, Polynomial.map_sum, ← Polynomial.coe_evalRingHom, map_sum, sum_range_succ,
      sum_eq_zero (fun j hj => ?_)]
    · simp
    · have hj := mem_range.1 hj
      simp only [Polynomial.coe_evalRingHom, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.eval_mul, Polynomial.eval_pow, hDx]
      rw [zero_pow (by omega), mul_zero]
  rw [h2] at h1
  have hx : x ≠ 0 := by simp [x, hs]
  have hc : (cF H J (univ : Finset (Fin k)) : ℚ) ≠ 0 := by exact_mod_cast hJ
  exact mul_ne_zero hc (pow_ne_zero _ hx) h1

/-- **Sharpness of the girth law** (unconstrained case): with flip girth `g ≥ 1` and a tiling
of the `k` times by `⌊k/g⌋` flip sets of admissible trajectories (`cF (k/g) univ ≠ 0`), the
exact denominator exponent is `⌊k/g⌋ + 1`. -/
theorem free_chain_exact_girth (hk : 1 ≤ k) (hR : ∀ a b, R a b) {g : ℕ} (hg : 1 ≤ g)
    (hG : FlipGirth H k g) (hJ : cF H (k / g) (univ : Finset (Fin k)) ≠ 0) :
    (∃ P : Polynomial ℤ, PowerSeries.mk (fun n => Matrix.trace (chainMat R H n ^ k)) *
        Dfree Q ^ (k / g + 1) = (P : PowerSeries ℤ)) ∧
      ¬ ∃ P : Polynomial ℤ, PowerSeries.mk (fun n => Matrix.trace (chainMat R H n ^ k)) *
        Dfree Q ^ (k / g) = (P : PowerSeries ℤ) := by
  refine free_chain_exact H hk hR hJ (fun j hj => ?_)
  by_contra h
  have h1 := cF_ne_zero_le H hG j univ h
  rw [card_univ, Fintype.card_fin] at h1
  have : k / g + 1 ≤ j := hj
  have h3 : (k / g + 1) * g ≤ j * g := Nat.mul_le_mul_right _ this
  have h4 := Nat.lt_div_mul_add (a := k) (show 0 < g by omega)
  rw [add_mul, one_mul] at h3
  nlinarith

/-- For total `R` the universal denominator `det(1 − z T0)` is `1 − s z`. -/
theorem Dpol_of_total (hR : ∀ a b, R a b) :
    Dpol R = 1 - Polynomial.C (Fintype.card Q : ℤ) * Polynomial.X := by
  rw [Dpol_eq]
  have hM : (1 - (Polynomial.X : Polynomial ℤ) • (T0 R).map Polynomial.C) =
      1 + Matrix.replicateCol Unit (fun _ : Q => -Polynomial.X) *
        Matrix.replicateRow Unit (fun _ : Q => (1 : Polynomial ℤ)) := by
    refine Matrix.ext fun i j => ?_
    simp [T0, hR, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, sub_eq_add_neg]
  rw [hM, Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct, sub_eq_add_neg]

/-- A non-zero term forces `cF (j+1) F ≠ 0`. -/
lemma cF_succ_ne_zero {j : ℕ} {F : Finset (Fin k)} {β : Traj Q k} (hβ : (flips β).Nonempty)
    (hs : flips β ⊆ F) (hok : Ok H β) (h : cF H j (F \ flips β) ≠ 0) : cF H (j + 1) F ≠ 0 := by
  simp only [cF]
  intro h0
  rw [sum_eq_zero_iff] at h0
  have := h0 β (mem_filter.2 ⟨mem_univ _, hβ⟩)
  rw [if_pos ⟨hs, hok⟩] at this
  exact h this

/-! ### Example: the free 3-state clock (chiral) model, `k = 6` -/

/-- Clock moves `a ↦ a + 1` on `ℤ/3`. -/
def clockH : Fin 3 → Fin 3 → Prop := fun a b => b = a + 1
instance : DecidableRel clockH := fun a b => by unfold clockH; infer_instance

/-- No constraint. -/
def totR : Fin 3 → Fin 3 → Prop := fun _ _ => True
instance : DecidableRel totR := fun _ _ => by unfold totR; infer_instance

lemma clock_graded : Graded clockH 3 (fun a => (a.val : ZMod 3)) := by
  intro a b _ h
  rw [clockH] at h
  subst h
  revert a
  decide

/-- **Sharpness of the girth law in an example.**  For the unconstrained 3-state clock model
and `k = 6`, `(∑ₙ Tr A_n^6 zⁿ)(1 − 3z)^3` is a polynomial but `(∑ₙ Tr A_n^6 zⁿ)(1 − 3z)^2` is
not: the exact exponent is `3 = ⌊6/3⌋ + 1`, strictly below the generic `⌊6/2⌋ + 1 = 4`. -/
theorem clock3_six_exact :
    (∃ P : Polynomial ℤ, PowerSeries.mk (fun n => Matrix.trace (chainMat totR clockH n ^ 6)) *
        Dfree (Fin 3) ^ 3 = (P : PowerSeries ℤ)) ∧
      ¬ ∃ P : Polynomial ℤ, PowerSeries.mk (fun n => Matrix.trace (chainMat totR clockH n ^ 6)) *
        Dfree (Fin 3) ^ 2 = (P : PowerSeries ℤ) := by
  have hG : FlipGirth clockH 6 3 := flipGirth_of_graded clockH clock_graded (by norm_num)
  have hJ : cF clockH (6 / 3) (univ : Finset (Fin 6)) ≠ 0 := by
    let β1 : Traj (Fin 3) 6 := ![0, 1, 2, 0, 0, 0]
    let β2 : Traj (Fin 3) 6 := ![0, 0, 0, 0, 1, 2]
    have f1 : flips β1 = {0, 1, 2} := by decide +kernel
    have f2 : flips β2 = {3, 4, 5} := by decide +kernel
    have o1 : Ok clockH β1 := by unfold Ok; decide +kernel
    have o2 : Ok clockH β2 := by unfold Ok; decide +kernel
    have hd : (univ : Finset (Fin 6)) \ flips β1 = flips β2 := by rw [f1, f2]; decide +kernel
    refine cF_succ_ne_zero clockH (β := β1) (by rw [f1]; decide) (subset_univ _) o1 ?_
    rw [hd]
    refine cF_succ_ne_zero clockH (β := β2) (by rw [f2]; decide) subset_rfl o2 ?_
    simp [cF]
  have h := free_chain_exact_girth (R := totR) clockH (k := 6) (by norm_num) (fun _ _ => trivial)
    (by norm_num) hG hJ
  rw [show (6 : ℕ) / 3 = 2 by norm_num] at h
  exact h

end APEX.Transfer.Universal

