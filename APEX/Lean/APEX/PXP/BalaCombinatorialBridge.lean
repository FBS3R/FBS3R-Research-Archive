import APEX.PXP.BalaResiduePaths
import APEX.PXP.BalaTransferCoeff
import APEX.PXP.BalaGaussianModes
import APEX.PXP.TwoUpTwoDownSpectralPeriod
import APEX.PXP.BalaUniversalPeriod
import Mathlib.Algebra.BigOperators.NatAntidiagonal

namespace APEX.PXP.BalaFirstCut
open Finset BalaCutTransfer BalaDescentCuts

noncomputable def stateCount (a n : ℕ) : ℚ :=
  if n ≠ 0 ∧ (a+n)%4 = 3 then residuePath a (a+n) else 0

@[simp] theorem stateCount_zero (a : ℕ) : stateCount a 0 = 0 := by
  simp [stateCount]

theorem stateCount_translate (k a n : ℕ) (hk : k % 4 = 0) :
    stateCount (k+a) n = stateCount a n := by
  have H : (k + (a + n)) % 4 = (a+n)%4 := by omega
  simp only [stateCount, add_assoc k a n, H, residuePath_translate k a (a+n) hk]

theorem stateCount_reduce {b n : ℕ} (h : b%4 = 0 ∨ b%4 = 3) :
    stateCount b n = if b%4 = 0 then stateCount 0 n else stateCount 3 n := by
  rcases h with h | h
  · rw [ite_eq_left h]
    simpa only [add_zero] using stateCount_translate b 0 n h
  · rw [ite_eq_right (by omega)]
    have hk : (b-3)%4 = 0 := by omega
    convert stateCount_translate (b-3) 3 n hk using 2; omega

theorem stateCount_general (a n : ℕ) :
    stateCount a n = (if n ≠ 0 ∧ (a+n)%4 = 3 then (((n.factorial : ℚ))⁻¹) else 0) -
      ∑ k ∈ range (n+1), (if 0 < k ∧ ((a+k)%4 = 0 ∨ (a+k)%4 = 3)
        then (((k.factorial : ℚ))⁻¹) * stateCount (a+k) (n-k) else 0) := by
  classical
  by_cases hn : n ≠ 0 ∧ (a+n)%4 = 3
  · simp only [stateCount, ite_eq_left hn, residuePath_first a (a+n), Nat.add_sub_cancel_left]
    congr 1
    have H (k : ℕ) (hk : k ∈ range (n+1)) :
        (if 0 < k ∧ ((a+k)%4 = 0 ∨ (a+k)%4 = 3)
          then (((k.factorial : ℚ))⁻¹) *
            (if n-k ≠ 0 ∧ (a+k+(n-k))%4 = 3 then residuePath (a+k) (a+k+(n-k)) else 0)
          else 0) =
        if a+k ∈ legalCuts a (a+n) then (((k.factorial : ℚ))⁻¹) *
          residuePath (a+k) (a+n) else 0 := by
      have hk' : k ≤ n := by simpa using hk
      have he : a+k+(n-k)=a+n := by omega
      by_cases h : a+k ∈ legalCuts a (a+n)
      · have hb := mem_legalCuts.mp h
        have h₀ : 0 < k ∧ ((a+k)%4 = 0 ∨ (a+k)%4 = 3) := ⟨by omega,hb.2.2⟩
        simp [h,h₀,he,hn.2,show n-k ≠ 0 by omega]
      · by_cases h₀ : 0 < k ∧ ((a+k)%4 = 0 ∨ (a+k)%4 = 3)
        · have hh : n-k = 0 := by
            simp only [mem_legalCuts] at h
            omega
          simp [h,h₀,hh]
        · simp [h,h₀]
    rw [sum_congr rfl H, ← sum_filter]
    symm
    apply Finset.sum_bij (fun k _ => a+k)
    · intro k hk
      exact (mem_filter.mp hk).2
    · intro k _ l _ h
      omega
    · intro b hb
      have h := mem_legalCuts.mp hb
      refine ⟨b-a, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, by omega⟩
      rwa [show a+(b-a) = b by omega]
    · intro k _
      rw [Nat.add_sub_cancel_left]
  · simp only [stateCount, ite_eq_right hn, zero_sub]
    symm
    rw [neg_eq_zero]
    apply sum_eq_zero
    intro k hk
    have hk' : k ≤ n := by simpa using hk
    have h : ¬ (n-k ≠ 0 ∧ (a+k+(n-k))%4=3) := by
      rw [show a+k+(n-k)=a+n by omega]
      omega
    simp [h]

#print axioms stateCount_general

theorem stateCount_special (a n : ℕ) (ha : a = 0 ∨ a = 3) :
    stateCount a n = cutWeight (3-a) n -
      cutConv ((4-a)%4) (stateCount 0) n - cutConv (3-a) (stateCount 3) n := by
  have E₀ (k : ℕ) : (k ≠ 0 ∧ k%4 = (4-a)%4) ↔ 0 < k ∧ (a+k)%4 = 0 := by
    rcases ha with rfl | rfl <;> omega
  have E₃ (k : ℕ) : (k ≠ 0 ∧ k%4 = 3-a) ↔ 0 < k ∧ (a+k)%4 = 3 := by
    rcases ha with rfl | rfl <;> omega
  rw [stateCount_general a n]
  unfold cutConv
  rw [sub_sub, ← sum_add_distrib, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  congr 1
  · have hn : (n ≠ 0 ∧ (a+n)%4=3) ↔ 0 < n ∧ (a+n)%4=3 := by omega
    unfold cutWeight
    simp only [E₃, hn]
    split <;> simp [one_div]
  · apply sum_congr rfl
    intro k _
    unfold cutWeight
    simp only [E₀,E₃]
    by_cases h0 : 0 < k ∧ (a+k)%4=0
    · have h3 : ¬ (0 < k ∧ (a+k)%4=3) := by omega
      have h : 0 < k ∧ ((a+k)%4=0 ∨ (a+k)%4=3) := ⟨h0.1,Or.inl h0.2⟩
      simp only [ite_eq_left h, ite_eq_left h0, ite_eq_right h3, zero_div, zero_mul,
        add_zero, one_div, stateCount_reduce (Or.inl h0.2), ite_eq_left h0.2]
    · by_cases h3 : 0 < k ∧ (a+k)%4=3
      · have h : 0 < k ∧ ((a+k)%4=0 ∨ (a+k)%4=3) := ⟨h3.1,Or.inr h3.2⟩
        have h00 : ¬ (a+k)%4=0 := by omega
        simp only [ite_eq_left h, ite_eq_right h0, ite_eq_left h3, zero_div, zero_mul,
          zero_add, one_div, stateCount_reduce (Or.inr h3.2), ite_eq_right h00]
      · have h : ¬ (0 < k ∧ ((a+k)%4=0 ∨ (a+k)%4=3)) := by omega
        simp [h,h0,h3]

theorem stateCount_eq_udEGF (n : ℕ) :
    stateCount 0 n = PowerSeries.coeff n APEX.PXP.TwoUpTwoDown.udEGF :=
  firstCut_coefficients_eq_udEGF (stateCount 0) (stateCount 3)
    (fun n => stateCount_special 0 n (Or.inl rfl))
    (fun n => stateCount_special 3 n (Or.inr rfl)) n

theorem bala_permutation_coefficient (n : ℕ) :
    (permutationCount n : ℚ) / (4*n+3).factorial =
      PowerSeries.coeff (4*n+3) APEX.PXP.TwoUpTwoDown.udEGF := by
  rw [← stateCount_eq_udEGF, stateCount, zero_add]
  rw [ite_eq_left (show 4*n+3 ≠ 0 ∧ (4*n+3)%4=3 by omega)]
  exact bala_permutation_residuePath n

#print axioms bala_permutation_coefficient

theorem balaCoeff_eq_permutationCount (n : ℕ) :
    BalaGaussianModes.balaCoeff n = (permutationCount n : ℤ) := by
  have H := BalaGaussianModes.balaCoeff_eq n
  unfold TwoUpTwoDown.seq at H
  rw [← bala_permutation_coefficient, mul_comm, div_mul_cancel₀ _ (by positivity)] at H
  exact_mod_cast H.symm

/-- Eventual periodicity of the actual UUDD permutation counts, not merely
of an auxiliary recurrence. -/
theorem permutationCount_all_moduli (m : ℕ) (hm : 0 < m) (n : ℕ) (hn : m^2 ≤ 4*n+3) :
    (permutationCount (n+(m^2).factorial) : ℤ) ≡ (permutationCount n : ℤ) [ZMOD m] := by
  simpa only [balaCoeff_eq_permutationCount] using BalaUniversalPeriod.bala_all_moduli m hm n hn

/-- Exact pointwise shift criterion, giving least pure period 2^(r-1). -/
theorem permutationCount_power_two (r n d : ℕ) :
    (permutationCount (n+d) : ℤ) ≡ (permutationCount n : ℤ) [ZMOD (2:ℕ)^r] ↔ 2^(r-1) ∣ d := by
  simpa only [balaCoeff_eq_permutationCount] using BalaTwoAdicShift.bala_power_two_shift_iff r n d

#print axioms balaCoeff_eq_permutationCount
#print axioms permutationCount_all_moduli
#print axioms permutationCount_power_two

theorem permutationCount_shift_1000 (n d : ℕ) :
    (permutationCount (n+d) : ℤ) ≡ (permutationCount n : ℤ) [ZMOD 1000] ↔ 100 ∣ d := by
  open TwoUpTwoDown in
    have H (k : ℕ) : (permutationCount k : ℤ) ≡ P k [ZMOD 1000] := by
      have h := (Classical.choose_spec (bala_mod_1000 k)).2
      change BalaGaussianModes.balaCoeff k ≡ P k [ZMOD 1000] at h
      simpa only [balaCoeff_eq_permutationCount] using h
  open TwoUpTwoDown in
    constructor
    · intro h
      exact Nat.dvd_of_mod_eq_zero (P_shift_requires_100 n d ((H _).symm.trans (h.trans (H _))))
    · rintro ⟨k,rfl⟩
      have K : ∀ j, P (n+100*j) ≡ P n [ZMOD 1000] := by
        intro j
        induction j with
        | zero => simp [Int.ModEq.refl]
        | succ j ih =>
          rw [Nat.mul_succ, ← Nat.add_assoc]
          exact (P_shift_100 _).trans ih
      exact (H _).trans ((K k).trans (H _).symm)

theorem spectralC_eq_permutationCount (n : ℕ) :
    TwoUpTwoDown.spectralC n = 4*((n : ℤ)+1)*(permutationCount n : ℤ) := by
  have H := TwoUpTwoDown.chainCount_even n
  rw [BalaGaussianModes.balaCoeff_eq, balaCoeff_eq_permutationCount] at H
  unfold TwoUpTwoDown.spectralC
  push_cast at H
  exact_mod_cast (show (APEX.PXP.TopCoefficient.chainCount (2*n+2) : ℚ) =
      4*((n : ℚ)+1)*(permutationCount n : ℚ) by rw [H]; ring)

#print axioms permutationCount_shift_1000
#print axioms spectralC_eq_permutationCount
end APEX.PXP.BalaFirstCut
