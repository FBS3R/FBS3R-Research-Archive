import APEX.PXP.BalaThreeProjection
import APEX.PXP.BalaNilMomentTransport
import APEX.PXP.BalaSevenMixedDefinition

namespace APEX.PXP.SevenProjection
open Finset AddMonoidAlgebra
open APEX.PXP.BalaExactPeriod APEX.PXP.BalaExplicitModes
open APEX.PXP.HurwitzGroupAlgebra APEX.PXP.BalaGaussianModes

theorem normalized_mixed_pow {p : ℕ} {R M ι : Type*} [CommRing R] [Nontrivial R]
    [AddCommMonoid M] [Fintype ι] [Fact p.Prime] [CharP R p]
    (w : ι → R) (b : ι → M) (hw : ∑ i,w i = 1) (hb : ∀ i, p^2 • b i = 0) :
    (∑ i, single (b i) (w i) : AddMonoidAlgebra R M)^ (p^2) = 1 := by
  let A := AddMonoidAlgebra R M
  let _ : CharP A p :=
    (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 (by
      rw [AddMonoidAlgebra.natCast_def, CharP.cast_eq_zero, single_zero])
  rw [sum_pow_char_pow p]
  let ψ : R →+* A := AddMonoidAlgebra.singleZeroRingHom
  calc
    _ = ∑ i, (ψ (w i))^(p^2) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [single_pow, hb, ← map_pow]
      rfl
    _ = 1 := by rw [← sum_pow_char_pow p, ← map_sum, hw, map_one, one_pow]

open APEX.PXP.ThreeNilpotentCertificate (coords gauss_omega_cast)
def rho7 {m : ℕ} (hm : 49 ∣ m) : Gauss m →+* K7 := gaussCast ((by decide : 7 ∣ 49).trans hm)
def tau7 {m : ℕ} (hm : 49 ∣ m) : Gauss m →+ M7 := (coords 49).comp (gaussCast hm).toAddMonoidHom
noncomputable def pushSeven {m : ℕ} (hm : 49 ∣ m) :
    AddMonoidAlgebra (Gauss m) (Gauss m) →+* AddMonoidAlgebra K7 M7 :=
  pushModes (rho7 hm) (tau7 hm)
@[simp] theorem pushSeven_single {m : ℕ} (hm : 49∣m) (x a : Gauss m) :
    pushSeven hm (single x a) = single (tau7 hm x) (rho7 hm a) := pushModes_single _ _ _ _

theorem rho7_half {m : ℕ} (hm : 49 ∣ m) (h : Gauss m) (hh : 2*h=1) :
    rho7 hm h = 4 := by
  have H := congrArg (rho7 hm) hh
  simp only [map_mul,map_ofNat,map_one] at H
  have E : (2 : K7)*4=1 := by decide
  linear_combination 4*H - (rho7 hm h)*E

theorem push_num7 {m : ℕ} (hm : 49 ∣ m) (h : Gauss m) (hh : 2*h=1) :
    pushSeven hm (numElement h QuadraticAlgebra.omega) = num49 := by
  simp only [numElement,num49,map_sum,pushSeven,pushModes_single]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  · fin_cases j <;> simp [tau7,numB,gauss_omega_cast,coords49,coords]
  · have H : rho7 hm QuadraticAlgebra.omega = QuadraticAlgebra.omega := gauss_omega_cast _
    fin_cases j <;> simp [numW, rho7_half hm h hh, H]

theorem push_den7 {m : ℕ} (hm : 49 ∣ m) (h : Gauss m) (hh : 2*h=1) :
    pushSeven hm (denElement h QuadraticAlgebra.omega) = den49 := by
  simp only [denElement,den49,map_sum,pushSeven,pushModes_single]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  · fin_cases j <;> simp [tau7,denB,gauss_omega_cast,coords49,coords]
  · fin_cases j <;> simp [denW,rho7_half hm h hh]

theorem den49_pow : den49^49 = 1 := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hc : ((7 : ℕ) : K7) = 0 := by
    ext
    · exact ZMod.natCast_self 7
    · rfl
  let _ : CharP K7 7 := (CharP.charP_iff_prime_eq_zero (by decide : Nat.Prime 7)).2 hc
  have hw : (∑ j : Fin 5, denW (4:K7) j) = 1 := by
    have hh : (2:K7)*4=1 := by decide
    simp [Fin.sum_univ_succ,denW]
    linear_combination (2*(4:K7)^2+4+1)*hh
  have hb (j : Fin 5) : (7^2 : ℕ) • coords 49 (denB (QuadraticAlgebra.omega : Gauss 49) j) = 0 := by
    have hz : (↑(7^2 : ℕ) : Gauss 49) = 0 := by
      change ((49 : ℕ) : Gauss 49) = 0
      ext
      · exact ZMod.natCast_self 49
      · rfl
    rw [← map_nsmul,nsmul_eq_mul,hz,zero_mul,map_zero]
  have H := normalized_mixed_pow (p:=7) (denW (4:K7))
    (fun j : Fin 5 => coords 49 (denB (QuadraticAlgebra.omega : Gauss 49) j)) hw hb
  exact H

theorem projected_quotient7 (s : ℕ) (hs : 1 ≤ s) (h : Gauss (7^(s+1))) (hh : 2*h=1) :
    pushSeven (pow_dvd_pow 7 (by omega : 2 ≤ s+1)) (quotientElement 7 s h QuadraticAlgebra.omega) =
    num49*den49^48 := by
  let m := 7^(s+1)
  let d := denElement h QuadraticAlgebra.omega
  let f := numElement h QuadraticAlgebra.omega
  let e := d^(7^(s+1)*7^s-1)
  have hz : (m : Gauss m)=0 := by
    ext
    · exact ZMod.natCast_self _
    · rfl
  have hw : ∑ j, denW h j = 1 := by
    simp [Fin.sum_univ_succ,denW]
    linear_combination (2*h^2+h+1)*hh
  have hD : d^(7^(s+1)*7^s)=1 := normalized_den_pow 7 s (by decide) hz _ _ hw
  have hde : e*d=1 := by
    change d^(7^(s+1)*7^s-1)*d=1
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_of_lt (by positivity)),hD]
  let hm : 49 ∣ m := pow_dvd_pow 7 (show 2 ≤ s+1 by omega)
  have L : den49^48 * pushSeven hm d=1 := by
    rw [push_den7 hm h hh,← pow_succ,den49_pow]
  change pushSeven hm (f*e) = _
  rw [show pushSeven hm (f*e) = pushSeven hm f * den49^48 from
    inverse_pushModes _ _ d e f hde (den49^48) L, push_num7 hm h hh]

#print axioms normalized_mixed_pow
#print axioms den49_pow
#print axioms projected_quotient7
def divide49 (b : Gauss 49) : Gauss 49 := ⟨(b.re.val/7 : ℕ),(b.im.val/7 : ℕ)⟩

theorem cast49_val : ∀ a : ZMod 49,
    (ZMod.castHom (by decide : 7 ∣ 49) (ZMod 7) a).val = a.val%7 := by decide

theorem div49_component (a : ZMod 49) (h : a.val%7=0) :
    a = (7 : ZMod 49)*((a.val/7 : ℕ):ZMod 49) := by
  rw [← Nat.cast_ofNat (n := 7),← Nat.cast_mul]
  rw [show 7*(a.val/7) = a.val by omega,ZMod.natCast_zmod_val]

theorem divides49_marker (b : Gauss 49) :
    (7 : Gauss 49)∣b ↔ b.re.val%7=0 ∧ b.im.val%7=0 := by
  change ((7 : ℕ) : Gauss 49) ∣ b ↔ _
  rw [gauss_p_divides_iff (by decide : 7∣49),QuadraticAlgebra.ext_iff]
  simp only [gaussCast_re,gaussCast_im,QuadraticAlgebra.re_zero,QuadraticAlgebra.im_zero]
  have E (a : ZMod 49) : ZMod.castHom (by decide : 7∣49) (ZMod 7) a = 0 ↔
      a.val%7=0 := by
    rw [← (ZMod.val_injective 7).eq_iff,cast49_val,ZMod.val_zero]
  rw [E,E]

theorem divides49_split (b : Gauss 49) (hb : (7 : Gauss 49)∣b) :
    b = 7*divide49 b := by
  obtain ⟨hr,hi⟩ := (divides49_marker b).1 hb
  have hRe : (7 : Gauss 49).re = (7 : ZMod 49) := by decide
  have hIm : (7 : Gauss 49).im = (0 : ZMod 49) := by decide
  ext
  · simpa [divide49, QuadraticAlgebra.re_mul,hRe,hIm] using div49_component b.re hr
  · simpa [divide49, QuadraticAlgebra.im_mul,hRe,hIm] using div49_component b.im hi

open Classical in
theorem test49_map (k : ℕ) (b : Gauss 49) :
    test49 k (coords 49 b) =
      gaussCast (by decide : 7∣49) (if (7 : Gauss 49)∣b then (divide49 b)^k else 0) := by
  unfold test49
  change (if b.re.val%7=0 ∧ b.im.val%7=0 then _ else _) = _
  by_cases h : (7:Gauss 49)∣b
  · rw [ite_eq_left ((divides49_marker b).1 h),ite_eq_left h,map_pow]
    congr 1
    ext <;> simp [divide49,coords]
  · rw [ite_eq_right (fun hb => h ((divides49_marker b).2 hb)),ite_eq_right h,map_zero]

theorem push_seven_eq_comp {m : ℕ} (hm : 49∣m) (x : AddMonoidAlgebra (Gauss m) (Gauss m)) :
    pushModes (gaussCast (by decide : 7∣49)) (coords 49)
      (pushModes (gaussCast hm) (gaussCast hm).toAddMonoidHom x) = pushSeven hm x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | single a r =>
    simp only [pushModes_single,pushSeven_single]
    congr 1
    exact DFunLike.congr_fun (gaussCast_comp (by decide : 7∣49) hm) r

open Classical in
theorem projected_divided_nil7 {m : ℕ} (hm : 49∣m) (k : ℕ)
    (x : AddMonoidAlgebra (Gauss m) (Gauss m)) :
    gaussCast (by decide : 7∣49) (dividedNilMoment 7 k divide49
      (pushModes (gaussCast hm) (gaussCast hm).toAddMonoidHom x)) =
      pairModes (test49 k) (pushSeven hm x) := by
  rw [← push_seven_eq_comp]
  unfold dividedNilMoment
  symm
  exact pairModes_push _ _ _ _ (test49_map k) _

#print axioms projected_divided_nil7

open ExactPeriod in
theorem seven_tower_least_preperiod_of_nonzero (s : ℕ)
    (low : ∀ n : ℕ, pairModes (test49 (4*n+3)) (num49*den49^48) ≠ 0) :
    leastPreperiod (7^(s+1)) = (s+1)/4 := by
  let m := 7^(s+1)
  let N := (s+1)/4
  let T := 12*7^s
  have hT : Tail (oddResidue m) N T := odd_prime_power_small_shift 7 s (by decide) (by decide)
  have htp : 0 < T := by dsimp [T]; positivity
  have hc : Nat.Coprime 2 m := prime_pow_coprime_two 7 (s+1) (by decide) (by decide)
  have hp : 0<m := by dsimp [m]; positivity
  have hB := oddResidue_tail m hc hp
  have hb : leastPreperiod m ≤ N := (exactPreperiod_le_iff hB).2 (tail_transfer hT htp hB)
  apply Nat.le_antisymm hb
  by_cases hn : N=0
  · omega
  have hN : 0 < N := by omega
  have hs : 1≤s := by dsimp [N] at *; omega
  let n := N-1
  let k := 4*n+3
  have hk : k = 4*N-1 := by dsimp [k,n]; omega
  have hks : k≤s := by dsimp [N] at *; omega
  have hm : 49 ∣ m := pow_dvd_pow 7 (show 2 ≤ s+1 by omega)
  let _ : NeZero m := ⟨hp.ne'⟩
  let _ : Fintype (Gauss m) := Fintype.ofEquiv _ (QuadraticAlgebra.equivProd (-1 : ZMod m) 0).symm
  let h := half m
  have hh : (2 : Gauss m)*h=1 := by
    have H := congrArg (algebraMap (ZMod m) (Gauss m)) (ZMod.coe_mul_inv_eq_one 2 hc)
    simp only [map_mul,map_one] at H
    exact H
  have hi : (QuadraticAlgebra.omega : Gauss m)^2 = -1 := by
    rw [pow_two,QuadraticAlgebra.omega_mul_omega_eq_mk]
    ext <;> simp [QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  let x := quotientElement 7 s h (QuadraticAlgebra.omega : Gauss m)
  have Hx (j : ℕ) : series x (4*j+3) = (balaCoeff j : Gauss m) := by
    have hz : (m : Gauss m)=0 := by
      ext
      · exact ZMod.natCast_self _
      · rfl
    rw [series_expand]
    exact (quotient_coeff 7 s (by decide) hz h QuadraticAlgebra.omega hh hi j).symm
  let f : Gauss m →+* Gauss 49 := gaussCast hm
  let c : Gauss 49 →+* K7 := gaussCast (by decide : 7∣49)
  have Hcomp (b : Gauss m) : c (f b) = gaussCast (dvd_pow_self 7 (Nat.succ_ne_zero s)) b :=
    DFunLike.congr_fun (gaussCast_comp (by decide : 7∣49) hm) b
  have hd (b : Gauss m) : (7:Gauss 49)∣f b ↔ (7:Gauss m)∣b := by
    change ((7:ℕ):Gauss 49)∣f b ↔ ((7:ℕ):Gauss m)∣b
    rw [gauss_p_divides_iff (by decide : 7∣49),gauss_p_divides_iff (dvd_pow_self 7 (Nat.succ_ne_zero s)),Hcomp]
  have hun (b : Gauss m) : ∃ u : Gauss m, (7:Gauss m)∣b → b=7*u := by
    by_cases h : (7:Gauss m)∣b
    · obtain ⟨u,hu⟩ := h
      exact ⟨u,fun _ => hu⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  choose u hu using hun
  have hCancel (z w : Gauss 49) (he : (7:Gauss 49)*z=(7:Gauss 49)*w) : c z=c w := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply (gauss_pow_annihilate_cast 7 1 (by decide) (z-w)).1
    rw [pow_one,mul_sub]
    change (7:Gauss 49)*z-(7:Gauss 49)*w=0
    rw [he,sub_self]
  have hPos (z : Gauss m) (he : (7:Gauss m)^s*z=0) : c (f z)=0 := by
    rw [Hcomp]
    exact (gauss_pow_annihilate_cast 7 s (by decide) z).1 he
  have hLow : c (dividedNilMoment 7 k divide49 (pushModes f f.toAddMonoidHom x)) ≠ 0 := by
    change gaussCast (by decide : 7∣49) (dividedNilMoment 7 k divide49
      (pushModes (gaussCast hm) (gaussCast hm).toAddMonoidHom x)) ≠ 0
    rw [projected_divided_nil7, show pushSeven hm x=num49*den49^48 from projected_quotient7 s hs h hh]
    exact low n
  have hHigh := nilMoment_nonzero_of_residue 7 k s f c u divide49 hd hu divides49_split
    hCancel hks hPos x hLow
  have hk' : s+1 ≤ k+(7^2-1)*7^s := by
    have hpw : 0 < (7:ℕ)^s := by positivity
    dsimp [N] at hk
    omega
  have diff := inert_nil_eq_neg_difference 7 s k (by decide) (by decide) hk' x
  have Hk : k+(7^2-1)*7^s = 4*(n+T)+3 := by dsimp [k,T]; ring
  rw [Hk,Hx,show k=4*n+3 from rfl,Hx] at diff
  by_contra ht
  have hl : leastPreperiod m ≤ n := by dsimp [n]; omega
  have hpast := tail_transfer ((exactPreperiod_le_iff hB).1 hl) (Nat.factorial_pos _) hT n le_rfl
  rw [oddResidue_eq m hc,oddResidue_eq m hc] at hpast
  have he := congrArg (algebraMap (ZMod m) (Gauss m)) hpast
  simp only [map_intCast] at he
  rw [he,sub_self] at diff
  exact hHigh (neg_eq_zero.mp diff.symm)

#print axioms seven_tower_least_preperiod_of_nonzero
end APEX.PXP.SevenProjection
