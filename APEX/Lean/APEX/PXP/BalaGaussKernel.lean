import APEX.PXP.BalaSharpLift
import Mathlib.NumberTheory.LegendreSymbol.Basic
namespace APEX.PXP.BalaExactPeriod

theorem zmod_annihilate_cast {m n : ℕ} (hm : 0 < m) (x : ZMod (m*n)) :
    (m : ZMod (m*n))*x = 0 ↔
      ZMod.castHom (dvd_mul_left n m) (ZMod n) x = 0 := by
  obtain ⟨z,rfl⟩ := ZMod.intCast_surjective x
  rw [map_intCast, ← Int.cast_natCast m, ← Int.cast_mul,
    ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_mul]
  exact Int.mul_dvd_mul_iff_left (by exact_mod_cast hm.ne')

theorem zmod_p_divides_iff {p n : ℕ} (hp : p ∣ n) (x : ZMod n) :
    (p : ZMod n) ∣ x ↔ ZMod.castHom hp (ZMod p) x = 0 := by
  constructor
  · rintro ⟨z,rfl⟩
    rw [map_mul,map_natCast,ZMod.natCast_self,zero_mul]
  · obtain ⟨z,rfl⟩ := ZMod.intCast_surjective x
    rw [map_intCast,ZMod.intCast_zmod_eq_zero_iff_dvd]
    rintro ⟨a,rfl⟩
    exact ⟨(a : ZMod n), by rw [Int.cast_mul,Int.cast_natCast]⟩

abbrev Gauss (n : ℕ) := QuadraticAlgebra (ZMod n) (-1) 0

def gaussCast {m n : ℕ} (hmn : m ∣ n) : Gauss n →+* Gauss m :=
  let c := ZMod.castHom hmn (ZMod m)
  { toFun := fun x => ⟨c x.re,c x.im⟩
    map_one' := by ext <;> first | exact map_one c | exact map_zero c
    map_zero' := by ext <;> simp
    map_add' := by intros; ext <;> simp
    map_mul' := by intros; ext <;> simp }

@[simp] theorem gaussCast_re {m n : ℕ} (h : m ∣ n) (x : Gauss n) :
    (gaussCast h x).re = ZMod.castHom h (ZMod m) x.re := rfl
@[simp] theorem gaussCast_im {m n : ℕ} (h : m ∣ n) (x : Gauss n) :
    (gaussCast h x).im = ZMod.castHom h (ZMod m) x.im := rfl

theorem gauss_annihilate_cast {m n : ℕ} (hm : 0 < m) (x : Gauss (m*n)) :
    (m : Gauss (m*n))*x = 0 ↔ gaussCast (dvd_mul_left n m) x = 0 := by
  rw [QuadraticAlgebra.ext_iff,QuadraticAlgebra.ext_iff]
  simpa only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
    QuadraticAlgebra.re_natCast,QuadraticAlgebra.im_natCast,
    QuadraticAlgebra.re_zero,QuadraticAlgebra.im_zero, gaussCast_re,gaussCast_im,
    mul_zero,zero_mul,add_zero] using
    and_congr (zmod_annihilate_cast hm x.re) (zmod_annihilate_cast hm x.im)

theorem gauss_p_divides_iff {p n : ℕ} (hp : p ∣ n) (x : Gauss n) :
    (p : Gauss n) ∣ x ↔ gaussCast hp x = 0 := by
  constructor
  · rintro ⟨z,rfl⟩
    rw [map_mul,map_natCast]
    have h : (p : Gauss p) = 0 := by
      ext <;> simp
    rw [h,zero_mul]
  · intro hx
    obtain ⟨a,ha⟩ := (zmod_p_divides_iff hp x.re).mpr (congrArg QuadraticAlgebra.re hx)
    obtain ⟨b,hb⟩ := (zmod_p_divides_iff hp x.im).mpr (congrArg QuadraticAlgebra.im hx)
    use ⟨a,b⟩
    ext <;> simpa [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] using ‹_›

theorem gaussCast_comp {l m n : ℕ} (h₁ : l ∣ m) (h₂ : m ∣ n) :
    (gaussCast h₁).comp (gaussCast h₂) = gaussCast (h₁.trans h₂) := by
  ext x
  · exact DFunLike.congr_fun (ZMod.castHom_comp h₁ h₂) x.re
  · exact DFunLike.congr_fun (ZMod.castHom_comp h₁ h₂) x.im

theorem gauss_pow_annihilate_cast (p s : ℕ) (hp : 0 < p) (x : Gauss (p^(s+1))) :
    (p : Gauss (p^(s+1)))^s*x = 0 ↔
      gaussCast (dvd_pow_self p (Nat.succ_ne_zero s)) x = 0 := by
  rw [← Nat.cast_pow]
  exact gauss_annihilate_cast (m := p^s) (n := p) (pow_pos hp _) x

theorem gauss_inert_nondivisible_power {p n : ℕ} (hp : p.Prime) (hi : p%4=3)
    (hn : p ∣ n) (x : Gauss n) (hx : ¬ (p : Gauss n) ∣ x) :
    ∃ u : Gauss n, x^(p^2-1) = 1 + (p : Gauss n)*u := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact (¬ IsSquare (-1 : ZMod p)) :=
    ⟨fun hs => ZMod.exists_sq_eq_neg_one_iff.mp hs hi⟩
  let F : Gauss n →+* Gauss p := gaussCast hn
  have hx' : F x ≠ 0 := fun h => hx ((gauss_p_divides_iff hn x).2 h)
  have he := gaussian_frobenius_square p hp (by omega) (F x)
  have heng : p^2-1+1=p^2 := Nat.sub_add_cancel (Nat.one_le_of_lt (pow_pos hp.pos _))
  have hw : (F x)^(p^2-1)=1 := by
    apply mul_right_cancel₀ hx'
    rw [← pow_succ,heng,he,one_mul]
  have hzero : F (x^(p^2-1)-1)=0 := by rw [map_sub,map_pow,map_one,hw,sub_self]
  obtain ⟨u,hu⟩ := (gauss_p_divides_iff hn _).2 hzero
  exact ⟨u, by linear_combination hu⟩

#print axioms gaussCast
#print axioms gauss_annihilate_cast
#print axioms gauss_p_divides_iff
#print axioms gaussCast_comp
#print axioms gauss_pow_annihilate_cast
#print axioms gauss_inert_nondivisible_power
end APEX.PXP.BalaExactPeriod
