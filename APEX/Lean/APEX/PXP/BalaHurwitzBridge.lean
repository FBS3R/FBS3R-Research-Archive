import APEX.PXP.HurwitzPeriodicity
import APEX.PXP.TwoUpTwoDown

/-! Candidate direct bridge from the actual rational formal power series to
the integer Hurwitz quotient theorem. Certification is pending CI. -/
namespace APEX.PXP.BalaHurwitzBridge
open Finset PowerSeries
open APEX.PXP.HurwitzPeriodicity APEX.PXP.TwoUpTwoDown APEX.PXP.Cantilever

/-- Integer coefficients of the denominator divided by two. -/
def D (n : ℕ) : ℤ :=
  if n = 0 then 1 else if n % 4 = 0 then -2 * (-4)^(n/4-1) else 0
/-- Integer coefficients of the numerator divided by two. -/
def V (n : ℕ) : ℤ := if n % 4 = 3 then 1 else 0

lemma D_zero : D 0 = 1 := by simp [D]

lemma bD_eq (n : ℕ) : bD n = 2 * D n := by
  by_cases hn : n = 0
  · subst n; norm_num [bD,D]
  · by_cases hm : n % 4 = 0
    · have hp : 0 < n/4 := by omega
      simp only [bD,D,if_neg hn,if_pos hm]
      have he : (-4 : ℤ)^(n/4) = (-4 : ℤ)^(n/4-1) * (-4) := by
        conv_lhs => rw [show n/4 = n/4-1+1 by omega]
        rw [pow_succ]
      rw [he]
      ring
    · simp [bD,D,hn,hm]

lemma bS_eq (n : ℕ) : bS n = 2 * V n := by
  by_cases h : n%4=3 <;> simp [bS,V,h]

lemma D_step (n : ℕ) : D (n+5) = -4 * D (n+1) := by
  have hm : (n+5)%4 = (n+1)%4 := by omega
  by_cases h : (n+1)%4 = 0
  · have hp : 0 < (n+1)/4 := by omega
    simp only [D, if_neg (by omega : n+5 ≠ 0), if_neg (by omega : n+1 ≠ 0),hm,if_pos h]
    rw [show (n+5)/4-1 = (n+1)/4-1+1 by omega,pow_succ]
    ring
  · simp [D,hm,h,show n+5 ≠ 0 by omega,show n+1 ≠ 0 by omega]

lemma V_step (n : ℕ) : V (n+4) = V n := by
  simp [V,show (n+4)%4=n%4 by omega]

lemma D_recurrence : HasRecurrence D := by
  refine ⟨5,by decide,fun j => if j.val=1 then -4 else 0,?_⟩
  intro n
  rw [D_step]
  simp [Fin.sum_univ_succ]

lemma V_recurrence : HasRecurrence V := by
  refine ⟨4,by decide,fun j => if j.val=0 then 1 else 0,?_⟩
  intro n
  rw [V_step]
  simp [Fin.sum_univ_succ]

/-- Every coefficient of the actual EGF, not an auxiliary guessed recurrence. -/
noncomputable def Q (n : ℕ) : ℚ := (n.factorial : ℚ) * coeff n udEGF

lemma Q_convolution (n : ℕ) :
    (∑ j ∈ range (n+1), (n.choose j : ℚ)*Q j*(D (n-j):ℚ)) = (V n : ℚ) := by
  have h := conv udEGF n
  have hh : udEGF * beamDen = udNum := div_mul_den udNum
  rw [hh,coeff_udNum] at h
  have hf : (n.factorial : ℚ) ≠ 0 := by positivity
  rw [mul_div_cancel₀ _ hf] at h
  have hsum : (∑ j ∈ range (n+1), (n.choose j : ℚ)*Q j*(bD (n-j):ℚ)) =
      2*(∑ j ∈ range (n+1), (n.choose j : ℚ)*Q j*(D (n-j):ℚ)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [bD_eq]
    push_cast
    ring
  change (bS n : ℚ) = (∑ j ∈ range (n+1), (n.choose j : ℚ)*Q j*(bD (n-j):ℚ)) at h
  rw [hsum,bS_eq] at h
  push_cast at h
  linarith

theorem Q_integral (n : ℕ) : ∃ z : ℤ, Q n = (z : ℚ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    choose! z hz using ih
    refine ⟨V n - ∑ j ∈ range n, (n.choose j : ℤ)*z j*D (n-j),?_⟩
    have h := Q_convolution n
    rw [sum_range_succ,Nat.choose_self,Nat.sub_self,D_zero] at h
    norm_num at h
    have hs : (∑ j ∈ range n, (n.choose j : ℚ)*Q j*(D (n-j):ℚ)) =
      ∑ j ∈ range n, (n.choose j : ℚ)*(z j : ℚ)*(D (n-j):ℚ) := by
      apply sum_congr rfl
      intro j hj
      rw [hz j (mem_range.mp hj)]
    rw [hs] at h
    push_cast
    linarith

noncomputable def q (n : ℕ) : ℤ := Classical.choose (Q_integral n)
lemma q_spec (n : ℕ) : Q n = (q n : ℚ) := Classical.choose_spec (Q_integral n)

lemma quotient_identity : hmul D q = V := by
  have h : hmul q D = V := by
    funext n
    rw [hmul_choose]
    have hn := Q_convolution n
    simp_rw [q_spec] at hn
    exact_mod_cast hn
  rw [hmul_comm,h]

/-- Exact integer realization of every original A131454 EGF coefficient. -/
theorem a131454_representation (n : ℕ) :
    seq udEGF n = (q (4*n+3) : ℚ) := q_spec (4*n+3)

/-- Direct specialization of the universal Hurwitz theorem to the actual
A131454 generating function, for every positive modulus. -/
theorem a131454_eventually_periodic (m : ℕ) (hm : 0 < m) :
    EventuallyPeriodic (fun n => (q (4*n+3) : ZMod m)) := by
  have h := integer_hurwitz_quotient_periodic m hm D V q D_zero
    D_recurrence V_recurrence (fun n => by
      have hh := congrFun quotient_identity n
      rwa [hmul_choose] at hh)
  obtain ⟨N,T,hT,h⟩ := h
  refine ⟨N,T,hT,?_⟩
  intro n hn
  have h0 := h (4*n+3) (by omega)
  have h1 := h (4*n+3+T) (by omega)
  have h2 := h (4*n+3+T+T) (by omega)
  have h3 := h (4*n+3+T+T+T) (by omega)
  change (q (4*(n+T)+3) : ZMod m) = (q (4*n+3) : ZMod m)
  rw [show 4*(n+T)+3 = 4*n+3+T+T+T+T by omega]
  exact h3.trans (h2.trans (h1.trans h0))

#print axioms a131454_representation
#print axioms a131454_eventually_periodic
end APEX.PXP.BalaHurwitzBridge
