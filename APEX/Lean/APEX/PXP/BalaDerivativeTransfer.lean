import APEX.PXP.BalaModeFirstDifference
import APEX.PXP.HurwitzNaturality
namespace APEX.PXP.BalaExactPeriod
open APEX.PXP.HurwitzGroupAlgebra AddMonoidAlgebra
open Classical in
noncomputable def residueDerivative {R : Type*} [CommRing R] (p k : ℕ)
    (u : R → R) (b : R) : R :=
  if (p : R) ∣ b then 0 else b^k * u b

theorem series_first_difference_pair {R : Type*} [CommRing R] {p : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (x : AddMonoidAlgebra R R) (u : R → R)
    (s k L : ℕ) (hz : (p : R)^(s+2)=0) (hk : s+2 ≤ k)
    (hu : ∀ b, b^L = 1 + (p : R)*u b ∨ (p : R) ∣ b) :
    series x (k+L*p^s) - series x k =
      (p : R)^(s+1) * pairModes (residueDerivative p k u) x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp [series]
  | add a b ha hb =>
    simp only [series, map_add] at ha hb ⊢
    rw [mul_add]
    linear_combination ha + hb
  | single b c =>
    rw [series_single, series_single, ← mul_sub, pairModes_single]
    rw [mode_first_difference hp hp3 b (u b) s k L hz hk (hu b)]
    unfold residueDerivative
    split_ifs <;> ring

open Classical in
theorem derivative_push_squared {R S K : Type*} [CommRing R] [CommRing S] [CommRing K]
    (p k L : ℕ) (f : R →+* S) (c : S →+* K) (u : R → R) (v : S → S)
    (hd : ∀ b, (p : S) ∣ f b ↔ (p : R) ∣ b)
    (hu : ∀ b, ¬ (p : R) ∣ b → b^L = 1 + (p : R)*u b)
    (hv : ∀ b, ¬ (p : S) ∣ b → b^L = 1 + (p : S)*v b)
    (hc : ∀ z w : S, (p : S)*z = (p : S)*w → c z = c w)
    (x : AddMonoidAlgebra R R) :
    (c.comp f) (pairModes (residueDerivative p k u) x) =
      c (pairModes (residueDerivative p k v) (pushModes f f.toAddMonoidHom x)) := by
  have H (b : R) : c (residueDerivative p k v (f b)) = c (f (residueDerivative p k u b)) := by
    unfold residueDerivative
    rw [hd]
    split_ifs with h
    · simp
    · have h' := hv (f b) (fun h' => h ((hd b).mp h'))
      have H' := congrArg f (hu b h)
      simp only [map_pow, map_add, map_one, map_mul, map_natCast] at H'
      have e : c (v (f b)) = c (f (u b)) := by
        apply hc
        linear_combination H' - h'
      simp only [map_mul, map_pow, e]
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simpa only [map_add] using congrArg₂ (· + ·) ha hb
  | single a r =>
    simp only [pairModes_single, pushModes_single, RingHom.comp_apply, map_mul]
    exact congrArg (c (f r) * ·) (H a).symm

theorem first_difference_nonzero_of_squared {R S K : Type*} [CommRing R] [CommRing S]
    [CommRing K] {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (s k L : ℕ) (f : R →+* S) (c : S →+* K) (u : R → R) (v : S → S)
    (hz : (p : R)^(s+2)=0) (hz₂ : (p : S)^2=0) (hk : s+2 ≤ k)
    (hd : ∀ b, (p : S) ∣ f b ↔ (p : R) ∣ b)
    (hu : ∀ b, ¬ (p : R) ∣ b → b^L = 1 + (p : R)*u b)
    (hv : ∀ b, ¬ (p : S) ∣ b → b^L = 1 + (p : S)*v b)
    (hc : ∀ z w : S, (p : S)*z = (p : S)*w → c z = c w)
    (hker₂ : ∀ z, c z=0 → (p : S)*z=0)
    (hker : ∀ z, (p : R)^(s+1)*z=0 → c (f z)=0)
    (x : AddMonoidAlgebra R R) :
    series (pushModes f f.toAddMonoidHom x) (k+L) ≠ series (pushModes f f.toAddMonoidHom x) k →
    series x (k+L*p^s) ≠ series x k := by
  intro hn he
  have H (b : R) : b^L=1+(p:R)*u b ∨ (p:R)∣b := by
    by_cases h : (p:R)∣b
    · exact Or.inr h
    · exact Or.inl (hu b h)
  have J (b : S) : b^L=1+(p:S)*v b ∨ (p:S)∣b := by
    by_cases h : (p:S)∣b
    · exact Or.inr h
    · exact Or.inl (hv b h)
  have h := series_first_difference_pair hp hp3 x u s k L hz hk H
  rw [he, sub_self] at h
  have e := hker _ h.symm
  have d := derivative_push_squared p k L f c u v hd hu hv hc x
  change c (f (pairModes (residueDerivative p k u) x)) = _ at d
  rw [e] at d
  have h₂ := series_first_difference_pair hp hp3 (pushModes f f.toAddMonoidHom x) v
    0 k L hz₂ (by omega) J
  simp only [pow_zero, mul_one, zero_add, pow_one] at h₂
  rw [hker₂ _ d.symm] at h₂
  exact hn (sub_eq_zero.mp h₂)

#print axioms series_first_difference_pair
#print axioms derivative_push_squared
#print axioms first_difference_nonzero_of_squared
end APEX.PXP.BalaExactPeriod
