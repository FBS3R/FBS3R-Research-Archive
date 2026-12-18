import APEX.PXP.BalaModeFirstDifference
import APEX.PXP.HurwitzNaturality
namespace APEX.PXP.BalaExactPeriod
open Finset
open APEX.PXP.HurwitzGroupAlgebra AddMonoidAlgebra

theorem general_add_prime_first {R : Type*} [CommRing R] {p : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (a b : R) (j : ℕ) (hj : 0 < j) :
    ∃ z, (a+(p:R)^j*b)^p = a^p+(p:R)^(j+1)*(a^(p-1)*b)+(p:R)^(j+2)*z := by
  let c := (p:R)^j*b
  let f (i : ℕ) : R := c^i*a^(p-i)*(p.choose i : ℕ)
  let S := ((range (p+1)).erase 0).erase 1
  have H : (a+c)^p = a^p+(p:R)^(j+1)*(a^(p-1)*b)+∑ i∈S,f i := by
    rw [add_comm a c, add_pow]
    change (∑ i ∈ range (p+1), f i) = _
    rw [← add_sum_erase _ _ (by simp : 0 ∈ range (p+1)),
        ← add_sum_erase _ _ (by simp [hp.pos] : 1 ∈ (range (p+1)).erase 0)]
    have H0 : f 0 = a^p := by simp [f]
    have H1 : f 1 = (p:R)^(j+1)*(a^(p-1)*b) := by
      simp only [f,c,pow_one,Nat.choose_one_right,pow_succ (p:R) j]
      ring
    rw [H0,H1,add_assoc]
  have Hd : (p:R)^(j+2) ∣ ∑ i∈ S,f i := by
    apply Finset.dvd_sum
    intro i hi
    have him : 2 ≤ i ∧ i ≤ p := by
      simp only [S,mem_erase,mem_range] at hi
      omega
    by_cases he : i=p
    · subst i
      have K : j+2 ≤ j*p := by
        have F := Nat.mul_le_mul_left j hp3
        omega
      apply dvd_trans (pow_dvd_pow _ K)
      simp only [f,c,mul_pow,← pow_mul,Nat.sub_self,pow_zero,mul_one,Nat.choose_self,Nat.cast_one]
      exact dvd_mul_right _ _
    · have hlt : i < p := by omega
      obtain ⟨q,hq⟩ := hp.dvd_choose_self (show i ≠ 0 by omega) hlt
      have K : j+2 ≤ j*i+1 := by
        have F := Nat.mul_le_mul_left j him.1
        omega
      apply dvd_trans (pow_dvd_pow _ K)
      dsimp [f,c]
      rw [mul_pow,← pow_mul,hq,Nat.cast_mul,pow_succ (p:R) (j*i)]
      exact ⟨b^i * a^(p-i) * q, by ring⟩
  obtain ⟨z,hz⟩ := Hd
  exact ⟨z, by simp only [c,H,hz]⟩

theorem general_add_prime_pow_first {R : Type*} [CommRing R] {p : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (a b : R) (s : ℕ) :
    ∃ z, (a+(p:R)*b)^(p^s) =
      a^(p^s)+(p:R)^(s+1)*(a^(p^s-1)*b)+(p:R)^(s+2)*z := by
  induction s with
  | zero => exact ⟨0, by simp⟩
  | succ s ih =>
    obtain ⟨z,hz⟩ := ih
    have H : (a+(p:R)*b)^(p^s) =
        a^(p^s)+(p:R)^(s+1)*(a^(p^s-1)*b+(p:R)*z) := by
      rw [hz,show s+2=s+1+1 by rfl,pow_succ (p:R) (s+1)]
      ring
    obtain ⟨v,hv⟩ := general_add_prime_first hp hp3 (a^(p^s))
      (a^(p^s-1)*b+(p:R)*z) (s+1) (by omega)
    rw [pow_succ p s, pow_mul, H, hv, ← pow_mul, ← pow_mul]
    have hn : 1 ≤ p^s := Nat.one_le_of_lt (pow_pos hp.pos _)
    have he : p^s*(p-1)+(p^s-1) = p^s*p-1 := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      have h := Nat.le_mul_of_pos_right (p^s) hp.pos
      omega
    use a^(p^s*(p-1))*z+v
    rw [show (p:R)^(s+1+1+1)=(p:R)^(s+1+1)*(p:R) by rw [pow_succ]]
    rw [← he, pow_add]
    ring

theorem homogeneous_mode_first {R : Type*} [CommRing R] {p : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (b u : R) (s k L : ℕ)
    (hz : (p : R)^(s+2)=0) (hk : p^s ≤ k)
    (hb : b^(L+1)=b+(p:R)*u) :
    b^(k+L*p^s)-b^k = (p:R)^(s+1)*(b^(k-1)*u) := by
  obtain ⟨z,h⟩ := general_add_prime_pow_first hp hp3 b u s
  rw [← hb, ← pow_mul, hz, zero_mul, add_zero] at h
  have H := congrArg (fun x => b^(k-p^s)*x) h
  rw [mul_add,← pow_add] at H
  have e₁ : k-p^s+(L+1)*p^s=k+L*p^s := by
    rw [Nat.add_mul, one_mul]
    omega
  have e₂ : k-p^s+p^s=k := by omega
  have e₃ : k-p^s+(p^s-1)=k-1 := by
    have := Nat.one_le_of_lt (pow_pos hp.pos s)
    omega
  rw [← pow_add, e₁,e₂] at H
  calc
    _ = b^(k-p^s)*((p:R)^(s+1)*(b^(p^s-1)*u)) := by linear_combination H
    _ = _ := by rw [← e₃,pow_add]; ring

theorem homogeneous_series_first {R : Type*} [CommRing R] {p : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (x : AddMonoidAlgebra R R) (u : R → R)
    (s k L : ℕ) (hz : (p : R)^(s+2)=0) (hk : p^s ≤ k)
    (hu : ∀ b, b^(L+1)=b+(p:R)*u b) :
    series x (k+L*p^s) - series x k =
      (p : R)^(s+1) * pairModes (fun b => b^(k-1)*u b) x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp [series]
  | add a b ha hb =>
    simp only [series, map_add] at ha hb ⊢
    rw [mul_add]
    linear_combination ha + hb
  | single b c =>
    rw [series_single, series_single, ← mul_sub, pairModes_single]
    rw [homogeneous_mode_first hp hp3 b (u b) s k L hz hk (hu b)]
    ring

theorem homogeneous_derivative_push {R S K : Type*} [CommRing R] [CommRing S] [CommRing K]
    (p k L : ℕ) (f : R →+* S) (c : S →+* K) (u : R → R) (v : S → S)
    (hu : ∀ b, b^(L+1)=b+(p:R)*u b) (hv : ∀ b, b^(L+1)=b+(p:S)*v b)
    (hc : ∀ z w : S, (p : S)*z = (p : S)*w → c z = c w)
    (x : AddMonoidAlgebra R R) :
    (c.comp f) (pairModes (fun b => b^(k-1)*u b) x) =
      c (pairModes (fun b => b^(k-1)*v b) (pushModes f f.toAddMonoidHom x)) := by
  have H (b : R) : c (v (f b)) = c (f (u b)) := by
    have h := congrArg f (hu b)
    simp only [map_pow, map_add, map_mul, map_natCast] at h
    apply hc
    linear_combination h - hv (f b)
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simpa only [map_add] using congrArg₂ (· + ·) ha hb
  | single a r =>
    simp only [pairModes_single,pushModes_single,RingHom.comp_apply,map_mul,map_pow]
    change c (f r) * (c (f a)^(k-1)*c (f (u a))) =
      c (f r)*(c (f a)^(k-1)*c (v (f a)))
    rw [H]

theorem homogeneous_nonzero_lifts {R S K : Type*} [CommRing R] [CommRing S] [CommRing K]
    {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (s k L : ℕ) (f : R →+* S) (c : S →+* K) (u : R → R) (v : S → S)
    (hz : (p : R)^(s+2)=0) (hz₂ : (p : S)^2=0) (hk : p^s ≤ k)
    (hu : ∀ b, b^(L+1)=b+(p:R)*u b) (hv : ∀ b, b^(L+1)=b+(p:S)*v b)
    (hc : ∀ z w : S, (p : S)*z = (p : S)*w → c z = c w)
    (hker₂ : ∀ z, c z=0 → (p : S)*z=0)
    (hker : ∀ z, (p : R)^(s+1)*z=0 → c (f z)=0)
    (x : AddMonoidAlgebra R R) :
    series (pushModes f f.toAddMonoidHom x) (k+L) ≠ series (pushModes f f.toAddMonoidHom x) k →
    series x (k+L*p^s) ≠ series x k := by
  intro hn he
  have h := homogeneous_series_first hp hp3 x u s k L hz hk hu
  rw [he, sub_self] at h
  have e := hker _ h.symm
  have d := homogeneous_derivative_push p k L f c u v hu hv hc x
  change c (f (pairModes (fun b => b^(k-1)*u b) x)) = _ at d
  rw [e] at d
  have ht := Nat.one_le_of_lt (pow_pos hp.pos s)
  have h₂ := homogeneous_series_first hp hp3 (pushModes f f.toAddMonoidHom x) v
    0 k L hz₂ (by simpa only [pow_zero] using ht.trans hk) hv
  simp only [pow_zero, mul_one, zero_add, pow_one] at h₂
  rw [hker₂ _ d.symm] at h₂
  exact hn (sub_eq_zero.mp h₂)

#print axioms general_add_prime_first
#print axioms general_add_prime_pow_first
#print axioms homogeneous_nonzero_lifts
end APEX.PXP.BalaExactPeriod
