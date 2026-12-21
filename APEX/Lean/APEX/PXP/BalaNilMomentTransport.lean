import APEX.PXP.HurwitzNaturality
import APEX.PXP.BalaGaussKernel

namespace APEX.PXP.BalaExactPeriod
open APEX.PXP.HurwitzGroupAlgebra AddMonoidAlgebra
open Classical in
noncomputable def nilMoment {R : Type*} [CommRing R] (p k : ℕ) :
    AddMonoidAlgebra R R →+ R :=
  pairModes (fun b => if (p:R)∣b then b^k else 0)

open Classical in
noncomputable def dividedNilMoment {R : Type*} [CommRing R] (p k : ℕ) (u : R → R) :
    AddMonoidAlgebra R R →+ R :=
  pairModes (fun b => if (p:R)∣b then (u b)^k else 0)

open Classical in
theorem nilMoment_divided {R : Type*} [CommRing R] (p k : ℕ) (u : R → R)
    (hu : ∀ b, (p:R)∣b → b=(p:R)*u b) (x : AddMonoidAlgebra R R) :
    nilMoment p k x = (p:R)^k * dividedNilMoment p k u x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simpa only [map_add, mul_add] using congrArg₂ (· + ·) ha hb
  | single a r =>
    simp only [nilMoment,dividedNilMoment,pairModes_single]
    split_ifs with h
    · have h' := congrArg (· ^ k) (hu a h)
      rw [mul_pow] at h'
      rw [h']
      ring
    · simp

open Classical in
theorem dividedNilMoment_cast {R S K : Type*} [CommRing R] [CommRing S] [CommRing K]
    (p k : ℕ) (f : R →+* S) (c : S →+* K) (u : R → R) (v : S → S)
    (hd : ∀ b, (p:S)∣f b ↔ (p:R)∣b)
    (hu : ∀ b, (p:R)∣b → b=(p:R)*u b)
    (hv : ∀ b, (p:S)∣b → b=(p:S)*v b)
    (hc : ∀ z w : S, (p:S)*z=(p:S)*w → c z=c w)
    (x : AddMonoidAlgebra R R) :
    c (f (dividedNilMoment p k u x)) =
      c (dividedNilMoment p k v (pushModes f f.toAddMonoidHom x)) := by
  have H (b : R) (hb : (p:R)∣b) : c (v (f b)) = c (f (u b)) := by
    have e := congrArg f (hu b hb)
    simp only [map_mul,map_natCast] at e
    apply hc
    exact (hv (f b) ((hd b).mpr hb)).symm.trans e
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simpa only [map_add] using congrArg₂ (· + ·) ha hb
  | single a r =>
    simp only [dividedNilMoment,pairModes_single,pushModes_single,map_mul]
    change c (f r)*c (f (if (p:R)∣a then (u a)^k else 0)) =
      c (f r)*c (if (p:S)∣f a then (v (f a))^k else 0)
    rw [hd]
    split_ifs with h
    · simp [H a h]
    · simp

theorem nilMoment_nonzero_of_residue {R S K : Type*} [CommRing R] [CommRing S] [CommRing K]
    (p k j : ℕ) (f : R →+* S) (c : S →+* K) (u : R → R) (v : S → S)
    (hd : ∀ b, (p:S)∣f b ↔ (p:R)∣b)
    (hu : ∀ b, (p:R)∣b → b=(p:R)*u b)
    (hv : ∀ b, (p:S)∣b → b=(p:S)*v b)
    (hc : ∀ z w : S, (p:S)*z=(p:S)*w → c z=c w)
    (hk : k≤j) (han : ∀ z, (p:R)^j*z=0 → c (f z)=0)
    (x : AddMonoidAlgebra R R)
    (h : c (dividedNilMoment p k v (pushModes f f.toAddMonoidHom x)) ≠ 0) :
    nilMoment p k x ≠ 0 := by
  intro e
  rw [nilMoment_divided p k u hu] at e
  have d : (p:R)^j*dividedNilMoment p k u x=0 := by
    rw [show j=j-k+k by omega,pow_add,mul_assoc,e,mul_zero]
  apply h
  rw [← dividedNilMoment_cast p k f c u v hd hu hv hc]
  exact han _ d

#print axioms nilMoment_nonzero_of_residue

theorem inert_nil_eq_neg_difference
    (p s k : ℕ) (hp : p.Prime) (hi : p%4=3)
    (hk : s+1 ≤ k+(p^2-1)*p^s)
    (x : AddMonoidAlgebra (Gauss (p^(s+1))) (Gauss (p^(s+1)))) :
    series x (k+(p^2-1)*p^s) - series x k = - nilMoment p k x := by
  classical
  let R := Gauss (p^(s+1))
  have hz : (p:R)^(s+1)=0 := by
    rw [← Nat.cast_pow]
    ext
    · exact ZMod.natCast_self _
    · rfl
  have H (b : R) : b^(k+(p^2-1)*p^s)-b^k = -(if (p:R)∣b then b^k else 0) := by
    by_cases h : (p:R)∣b
    · rw [ite_eq_left h]
      obtain ⟨u,rfl⟩ := h
      have hh := pow_dvd_pow (p:R) hk
      obtain ⟨v,hv⟩ := hh
      rw [mul_pow,hv,hz,zero_mul,zero_mul,zero_sub]
    · rw [ite_eq_right h,neg_zero]
      obtain ⟨u,hu⟩ := gauss_inert_nondivisible_power hp hi (dvd_pow_self p (Nat.succ_ne_zero s)) b h
      have E : (p:R) ∣ b^(p^2-1)-1 := ⟨u, by linear_combination hu⟩
      have E' := pow_lift_sub p hp (b^(p^2-1)) 1 E s
      rw [← pow_mul,one_pow,hz,zero_dvd_iff,sub_eq_zero] at E'
      rw [pow_add b k ((p^2-1)*p^s),E',mul_one,sub_self]
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp [series]
  | add a b ha hb =>
    simp only [series,map_add] at ha hb ⊢
    linear_combination ha+hb
  | single b c =>
    rw [series_single,series_single,← mul_sub]
    simp only [nilMoment,pairModes_single]
    rw [H]
    ring

#print axioms inert_nil_eq_neg_difference
end APEX.PXP.BalaExactPeriod
