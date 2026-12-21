import APEX.PXP.BalaThreeProjection
import APEX.PXP.BalaGaussKernel
import APEX.PXP.BalaThreeMoment
import APEX.PXP.BalaNilMomentTransport
import APEX.PXP.BalaExplicitModes

namespace APEX.PXP.ThreeNilpotentCertificate
open APEX.PXP.BalaExactPeriod APEX.PXP.BalaExplicitModes APEX.PXP.HurwitzGroupAlgebra
open AddMonoidAlgebra Finset ExactPeriod BalaGaussianModes

def divide9 (b : Gauss 9) : Gauss 9 := ⟨(b.re.val/3 : ℕ),(b.im.val/3 : ℕ)⟩

theorem cast9_val : ∀ a : ZMod 9,
    (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3) a).val = a.val%3 := by decide

theorem div9_component (a : ZMod 9) (h : a.val%3=0) :
    a = (3 : ZMod 9)*((a.val/3 : ℕ):ZMod 9) := by
  rw [← Nat.cast_ofNat (n := 3),← Nat.cast_mul]
  rw [show 3*(a.val/3) = a.val by omega,ZMod.natCast_zmod_val]

theorem divides9_marker (b : Gauss 9) :
    (3 : Gauss 9)∣b ↔ b.re.val%3=0 ∧ b.im.val%3=0 := by
  change ((3 : ℕ) : Gauss 9) ∣ b ↔ _
  rw [gauss_p_divides_iff (by decide : 3∣9),QuadraticAlgebra.ext_iff]
  simp only [gaussCast_re,gaussCast_im,QuadraticAlgebra.re_zero,QuadraticAlgebra.im_zero]
  have E (a : ZMod 9) : ZMod.castHom (by decide : 3∣9) (ZMod 3) a = 0 ↔
      a.val%3=0 := by
    rw [← (ZMod.val_injective 3).eq_iff,cast9_val,ZMod.val_zero]
  rw [E,E]

theorem divides9_split (b : Gauss 9) (hb : (3 : Gauss 9)∣b) :
    b = 3*divide9 b := by
  obtain ⟨hr,hi⟩ := (divides9_marker b).1 hb
  have hRe : (3 : Gauss 9).re = (3 : ZMod 9) := by decide
  have hIm : (3 : Gauss 9).im = (0 : ZMod 9) := by decide
  ext
  · simpa [divide9, QuadraticAlgebra.re_mul,hRe,hIm] using div9_component b.re hr
  · simpa [divide9, QuadraticAlgebra.im_mul,hRe,hIm] using div9_component b.im hi

open Classical in
theorem test9_map (k : ℕ) (b : Gauss 9) :
    test9 k (coords 9 b) =
      gaussCast (by decide : 3∣9) (if (3 : Gauss 9)∣b then (divide9 b)^k else 0) := by
  unfold test9
  change (if b.re.val%3=0 ∧ b.im.val%3=0 then _ else _) = _
  by_cases h : (3:Gauss 9)∣b
  · rw [ite_eq_left ((divides9_marker b).1 h),ite_eq_left h,map_pow]
    congr 1
    ext <;> simp [divide9,coords]
  · rw [ite_eq_right (fun hb => h ((divides9_marker b).2 hb)),ite_eq_right h,map_zero]

theorem push_three_eq_comp {m : ℕ} (hm : 9∣m) (x : AddMonoidAlgebra (Gauss m) (Gauss m)) :
    pushModes (gaussCast (by decide : 3∣9)) (coords 9)
      (pushModes (gaussCast hm) (gaussCast hm).toAddMonoidHom x) = pushThree hm x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | single a r =>
    simp only [pushModes_single,pushThree_single]
    congr 1
    exact DFunLike.congr_fun (gaussCast_comp (by decide : 3∣9) hm) r

open Classical in
theorem projected_divided_nil {m : ℕ} (hm : 9∣m) (k : ℕ)
    (x : AddMonoidAlgebra (Gauss m) (Gauss m)) :
    gaussCast (by decide : 3∣9) (dividedNilMoment 3 k divide9
      (pushModes (gaussCast hm) (gaussCast hm).toAddMonoidHom x)) =
      pairModes (test9 k) (pushThree hm x) := by
  rw [← push_three_eq_comp]
  unfold dividedNilMoment
  symm
  exact pairModes_push _ _ _ _ (test9_map k) _

#print axioms projected_divided_nil

theorem three_tower_least_preperiod (s : ℕ) :
    leastPreperiod (3^(s+1)) = (s+1)/4 := by
  let m := 3^(s+1)
  let N := (s+1)/4
  let T := 2*3^s
  have hT : Tail (oddResidue m) N T := odd_prime_power_small_shift 3 s (by decide) (by decide)
  have htp : 0 < T := by dsimp [T]; positivity
  have hc : Nat.Coprime 2 m := prime_pow_coprime_two 3 (s+1) (by decide) (by decide)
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
  have hm : 9 ∣ m := pow_dvd_pow 3 (show 2 ≤ s+1 by omega)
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
  let x := quotientElement 3 s h (QuadraticAlgebra.omega : Gauss m)
  have Hx (j : ℕ) : series x (4*j+3) = (balaCoeff j : Gauss m) := by
    have hz : (m : Gauss m)=0 := by
      ext
      · exact ZMod.natCast_self _
      · rfl
    rw [series_expand]
    exact (quotient_coeff 3 s (by decide) hz h QuadraticAlgebra.omega hh hi j).symm
  let f : Gauss m →+* Gauss 9 := gaussCast hm
  let c : Gauss 9 →+* K := gaussCast (by decide : 3∣9)
  have Hcomp (b : Gauss m) : c (f b) = gaussCast (dvd_pow_self 3 (Nat.succ_ne_zero s)) b :=
    DFunLike.congr_fun (gaussCast_comp (by decide : 3∣9) hm) b
  have hd (b : Gauss m) : (3:Gauss 9)∣f b ↔ (3:Gauss m)∣b := by
    change ((3:ℕ):Gauss 9)∣f b ↔ ((3:ℕ):Gauss m)∣b
    rw [gauss_p_divides_iff (by decide : 3∣9),gauss_p_divides_iff (dvd_pow_self 3 (Nat.succ_ne_zero s)),Hcomp]
  have hun (b : Gauss m) : ∃ u : Gauss m, (3:Gauss m)∣b → b=3*u := by
    by_cases h : (3:Gauss m)∣b
    · obtain ⟨u,hu⟩ := h
      exact ⟨u,fun _ => hu⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  choose u hu using hun
  have hCancel (z w : Gauss 9) (he : (3:Gauss 9)*z=(3:Gauss 9)*w) : c z=c w := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply (gauss_pow_annihilate_cast 3 1 (by decide) (z-w)).1
    rw [pow_one,mul_sub]
    change (3:Gauss 9)*z-(3:Gauss 9)*w=0
    rw [he,sub_self]
  have hPos (z : Gauss m) (he : (3:Gauss m)^s*z=0) : c (f z)=0 := by
    rw [Hcomp]
    exact (gauss_pow_annihilate_cast 3 s (by decide) z).1 he
  have hLow : c (dividedNilMoment 3 k divide9 (pushModes f f.toAddMonoidHom x)) ≠ 0 := by
    change gaussCast (by decide : 3∣9) (dividedNilMoment 3 k divide9
      (pushModes (gaussCast hm) (gaussCast hm).toAddMonoidHom x)) ≠ 0
    rw [projected_divided_nil, show pushThree hm x=num9K*den9K^8 from projected_quotient s hs h hh,
      pair_quotient_moment, hk, moment_exact N hN]
    exact (isUnit_neg_one (α := K) |>.pow N).ne_zero
  have hHigh := nilMoment_nonzero_of_residue 3 k s f c u divide9 hd hu divides9_split
    hCancel hks hPos x hLow
  have hk' : s+1 ≤ k+(3^2-1)*3^s := by
    have hpw : 0 < (3:ℕ)^s := by positivity
    dsimp [N] at hk
    omega
  have diff := inert_nil_eq_neg_difference 3 s k (by decide) (by decide) hk' x
  have Hk : k+(3^2-1)*3^s = 4*(n+T)+3 := by dsimp [k,T]; ring
  rw [Hk,Hx,show k=4*n+3 from rfl,Hx] at diff
  by_contra ht
  have hl : leastPreperiod m ≤ n := by dsimp [n]; omega
  have hpast := tail_transfer ((exactPreperiod_le_iff hB).1 hl) (Nat.factorial_pos _) hT n le_rfl
  rw [oddResidue_eq m hc,oddResidue_eq m hc] at hpast
  have he := congrArg (algebraMap (ZMod m) (Gauss m)) hpast
  simp only [map_intCast] at he
  rw [he,sub_self] at diff
  exact hHigh (neg_eq_zero.mp diff.symm)

#print axioms three_tower_least_preperiod
end APEX.PXP.ThreeNilpotentCertificate
