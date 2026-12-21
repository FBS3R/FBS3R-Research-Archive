import APEX.PXP.ExactPeriod
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.GCDMonoid.Finset

namespace APEX.PXP.FiniteModeMinimal
open ExactPeriod Finset
variable {K : Type*} [Field K] [DecidableEq K]

def modeSum (s : Finset K) (c : K → K) (n : ℕ) : K :=
  ∑ a ∈ s, c a * a^n

/-- Distinct exponential modes are independent. In fact the first
card(s) consecutive evaluations suffice. -/
theorem coefficients_zero (s : Finset K) (c : K → K)
    (hz : ∀ n < s.card, modeSum s c n = 0) : ∀ a ∈ s, c a = 0 := by
  induction s using Finset.induction_on generalizing c with
  | empty => simp
  | insert x s hx ih =>
    let q (a : K) := c a * (a - x)
    have hq (n : ℕ) (hn : n < s.card) : modeSum s q n = 0 := by
      have z₁ := hz (n+1) (by rwa [card_insert_of_notMem hx, Nat.add_lt_add_iff_right])
      have z₀ := hz n (by rw [card_insert_of_notMem hx]; omega)
      simp only [modeSum, sum_insert hx] at z₁ z₀
      calc
        modeSum s q n = (∑ a ∈ s, c a * a^(n+1)) - x * (∑ a ∈ s, c a * a^n) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro a _
          simp only [q, pow_succ]
          ring
        _ = 0 := by rw [pow_succ] at z₁; linear_combination z₁ - x * z₀
    have hc (a : K) (ha : a ∈ s) : c a = 0 := by
      have h := ih q hq a ha
      exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr fun hh => hx (hh ▸ ha))
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · have h := hz 0 (by rw [card_insert_of_notMem hx]; omega)
      have hsum : (∑ b ∈ s, c b) = 0 := Finset.sum_eq_zero hc
      simpa [modeSum, hx, hsum] using h
    · exact hc a ha

/-- All eventual periods are already periods at index zero if all active
bases are nonzero. Cancellation across distinct bases cannot hide a period. -/
theorem tail_iff_active_pow (s : Finset K) (c : K → K)
    (h₀ : ∀ a ∈ s, a ≠ 0) (N d : ℕ) :
    Tail (modeSum s c) N d ↔ ∀ a ∈ s, c a ≠ 0 → a^d = 1 := by
  constructor
  · intro ht a ha hca
    let q (b : K) := c b * b^N * (b^d - 1)
    have hq (n : ℕ) : modeSum s q n = 0 := by
      have e := ht (N+n) (by omega)
      calc
        modeSum s q n = modeSum s c (N+n+d) - modeSum s c (N+n) := by
          unfold modeSum
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp only [q, pow_add]
          ring
        _ = 0 := sub_eq_zero.mpr e
    have hz := coefficients_zero s q (fun n _ => hq n) a ha
    exact sub_eq_zero.mp <| (mul_eq_zero.mp hz).resolve_left (mul_ne_zero hca (pow_ne_zero _ (h₀ a ha)))
  · intro h n _
    unfold modeSum
    refine Finset.sum_congr rfl fun a ha => ?_
    by_cases hc : c a = 0
    · simp [hc]
    · rw [pow_add, h a ha hc, mul_one]

def active (s : Finset K) (c : K → K) : Finset K :=
  s.filter (fun a => c a ≠ 0)

noncomputable def orderLcm (s : Finset K) (c : K → K) : ℕ :=
  (active s c).lcm orderOf

theorem tail_iff_orderLcm_dvd (s : Finset K) (c : K → K)
    (h₀ : ∀ a ∈ s, a ≠ 0) (N d : ℕ) :
    Tail (modeSum s c) N d ↔ orderLcm s c ∣ d := by
  rw [tail_iff_active_pow s c h₀, orderLcm, Finset.lcm_dvd_iff]
  simp [active, orderOf_dvd_iff_pow_eq_one]

theorem card_active_le_period (s : Finset K) (c : K → K)
    (h₀ : ∀ a ∈ s, a ≠ 0) {N d : ℕ} (hd : 0 < d)
    (ht : Tail (modeSum s c) N d) : (active s c).card ≤ d := by
  let P : Polynomial K := Polynomial.X ^ d - Polynomial.C 1
  have hp : P ≠ 0 := Polynomial.X_pow_sub_C_ne_zero hd 1
  have hsub : (active s c).val ≤ P.roots := by
    refine Finset.val_le_iff_val_subset.mpr ?_
    intro a ha
    have H := Finset.mem_filter.mp (show a ∈ active s c from ha)
    have hpow := (tail_iff_active_pow s c h₀ N d).mp ht a H.1 H.2
    exact (Polynomial.mem_roots hp).mpr (by simp [P, hpow])
  exact (Multiset.card_le_card hsub).trans (Polynomial.card_roots_X_pow_sub_C hd 1)

theorem orderLcm_eq_period_of_large_support (s : Finset K) (c : K → K)
    (h₀ : ∀ a ∈ s, a ≠ 0) {N T : ℕ} (hT : Tail (modeSum s c) N T) (hTp : 0 < T)
    (hsize : T / 2 < (active s c).card) : orderLcm s c = T := by
  let L := orderLcm s c
  have hdiv : L ∣ T := (tail_iff_orderLcm_dvd s c h₀ N T).mp hT
  have hL : 0 < L := Nat.pos_of_dvd_of_pos hdiv hTp
  have htL := (tail_iff_orderLcm_dvd s c h₀ N L).mpr (dvd_refl _)
  have hc := card_active_le_period s c h₀ hL htL
  obtain ⟨q,hq⟩ := hdiv
  have hq1 : q = 1 := by
    by_contra hn
    have hqp : q ≠ 0 := by intro he; simp [he] at hq; omega
    have hmul := Nat.mul_le_mul_left L (show 2 ≤ q by omega)
    rw [← hq] at hmul
    omega
  change L = T
  simp [hq, hq1]

#print axioms card_active_le_period
#print axioms orderLcm_eq_period_of_large_support
#print axioms coefficients_zero
#print axioms tail_iff_active_pow
#print axioms tail_iff_orderLcm_dvd
end APEX.PXP.FiniteModeMinimal
