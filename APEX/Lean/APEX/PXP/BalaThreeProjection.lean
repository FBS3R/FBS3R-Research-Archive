import APEX.PXP.BalaThreeDenominatorBridge
import APEX.PXP.BalaGaussKernel
import APEX.PXP.BalaExplicitModes
import APEX.PXP.HurwitzNaturality

namespace APEX.PXP.ThreeNilpotentCertificate
open APEX.PXP.BalaExactPeriod APEX.PXP.BalaExplicitModes
open APEX.PXP.HurwitzGroupAlgebra APEX.PXP.BalaGaussianModes AddMonoidAlgebra

def coords (m : ℕ) : Gauss m →+ ZMod m × ZMod m where
  toFun x := (x.re,x.im)
  map_zero' := rfl
  map_add' _ _ := rfl

def rho {m : ℕ} (hm : 9 ∣ m) : Gauss m →+* K := gaussCast ((by decide : 3 ∣ 9).trans hm)

def tau {m : ℕ} (hm : 9 ∣ m) : Gauss m →+ M :=
  (coords 9).comp (gaussCast hm).toAddMonoidHom

noncomputable def pushThree {m : ℕ} (hm : 9 ∣ m) :
    AddMonoidAlgebra (Gauss m) (Gauss m) →+* AddMonoidAlgebra K M :=
  pushModes (rho hm) (tau hm)

@[simp] theorem gauss_omega_cast {m n : ℕ} (hd : m∣n) :
    gaussCast hd (QuadraticAlgebra.omega : Gauss n) = QuadraticAlgebra.omega := by
  ext
  · change ZMod.castHom hd (ZMod m) 0 = 0
    exact map_zero _
  · change ZMod.castHom hd (ZMod m) 1 = 1
    exact map_one _

theorem tau_apply {m : ℕ} (hm : 9∣m) (x : Gauss m) :
    tau hm x = ((ZMod.castHom hm (ZMod 9)) x.re, (ZMod.castHom hm (ZMod 9)) x.im) := rfl

@[simp] theorem coords_omega (m : ℕ) :
    coords m (QuadraticAlgebra.omega : Gauss m) = (0,1) := rfl
@[simp] theorem coords_one (m : ℕ) : coords m 1 = (1,0) := rfl
@[simp] theorem tau_one {m : ℕ} (hm : 9∣m) : tau hm 1 = (1,0) := by
  change coords 9 (gaussCast hm 1) = _
  rw [map_one,coords_one]
@[simp] theorem tau_omega {m : ℕ} (hm : 9∣m) :
    tau hm (QuadraticAlgebra.omega : Gauss m) = (0,1) := by
  change coords 9 (gaussCast hm QuadraticAlgebra.omega) = _
  rw [gauss_omega_cast,coords_omega]

@[simp] theorem pushThree_single {m : ℕ} (hm : 9∣m) (x a : Gauss m) :
    pushThree hm (single x a) = single (tau hm x) (rho hm a) := pushModes_single _ _ _ _

theorem rho_half {m : ℕ} (hm : 9∣m) (h : Gauss m) (hh : 2*h=1) :
    rho hm h = 2 := by
  have H := congrArg (rho hm) hh
  simp only [map_mul,map_ofNat,map_one] at H
  have E : (2 : K)*2=1 := by decide
  linear_combination 2*H - (rho hm h)*E

theorem push_three_num {m : ℕ} (hm : 9∣m) (h : Gauss m) (hh : 2*h=1) :
    pushThree hm (numElement h QuadraticAlgebra.omega) = num9K := by
  have H : rho hm QuadraticAlgebra.omega = QuadraticAlgebra.omega := gauss_omega_cast _
  have E : (2:K)^2=1 := by decide
  simp [numElement, num9K, Fin.sum_univ_succ, numB, numW, rho_half hm h hh, H, E]
  ac_rfl

theorem push_three_den {m : ℕ} (hm : 9∣m) (h : Gauss m) (hh : 2*h=1) :
    pushThree hm (denElement h QuadraticAlgebra.omega) = den9K := by
  have E : (2:K)^3=2 := by decide
  have H (m : ℕ) : (QuadraticAlgebra.omega : Gauss m)^2 = -1 := by
    rw [pow_two, QuadraticAlgebra.omega_mul_omega_eq_mk]
    ext <;> simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  have h₃ : (QuadraticAlgebra.omega : Gauss m)*(1+QuadraticAlgebra.omega) =
    -1+QuadraticAlgebra.omega := by
    have := H m
    linear_combination this
  have h₄ : (-(QuadraticAlgebra.omega : Gauss m))*(1+QuadraticAlgebra.omega) =
    1-QuadraticAlgebra.omega := by
    have := H m
    linear_combination -this
  have D : den9K = single (0,0) 2 + single (1,1) 2 + single (-1,-1) 2 +
      single (-1,1) 2 + single (1,-1) 2 := by
    simp [den9K,den9,enc,shifts]
    have K₂ : (2 : K[M]) = single 0 2 := by
      exact AddMonoidAlgebra.natCast_def 2
    rw [map_ofNat,K₂]
    simp [mul_add]
    ac_rfl
  simp [denElement,D,Fin.sum_univ_succ,denB,denW,rho_half hm h hh,E,h₃,h₄,sub_eq_add_neg]
  change single (0,0) 2 + _ = _
  abel

theorem projected_quotient (s : ℕ) (hs : 1 ≤ s) (h : Gauss (3^(s+1))) (hh : 2*h=1) :
    pushThree (pow_dvd_pow 3 (by omega : 2 ≤ s+1)) (quotientElement 3 s h QuadraticAlgebra.omega) =
    num9K*den9K^8 := by
  let m := 3^(s+1)
  let d := denElement h QuadraticAlgebra.omega
  let f := numElement h QuadraticAlgebra.omega
  let e := d^(3^(s+1)*3^s-1)
  have hz : (m : Gauss m)=0 := by
    ext
    · exact ZMod.natCast_self _
    · rfl
  have hw : ∑ j, denW h j = 1 := by
    simp [Fin.sum_univ_succ,denW]
    linear_combination (2*h^2+h+1)*hh
  have hD : d^(3^(s+1)*3^s)=1 := normalized_den_pow 3 s (by decide) hz _ _ hw
  have hde : e*d=1 := by
    change d^(3^(s+1)*3^s-1)*d=1
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_of_lt (by positivity)),hD]
  let hm : 9 ∣ m := pow_dvd_pow 3 (show 2 ≤ s+1 by omega)
  have L : den9K^8 * pushThree hm d=1 := by
    rw [push_three_den hm h hh,← pow_succ,den9K_ninth]
  change pushThree hm (f*e) = _
  rw [show pushThree hm (f*e) = pushThree hm f * den9K^8 from
    inverse_pushModes _ _ d e f hde (den9K^8) L, push_three_num hm h hh]

#print axioms push_three_num
#print axioms push_three_den
#print axioms projected_quotient
end APEX.PXP.ThreeNilpotentCertificate
