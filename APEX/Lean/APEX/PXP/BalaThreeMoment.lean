import APEX.PXP.BalaThreeDenominatorBridge
import APEX.PXP.HurwitzNaturality

namespace APEX.PXP.ThreeNilpotentCertificate
open AddMonoidAlgebra Finset APEX.PXP.HurwitzGroupAlgebra
noncomputable def test9 (k : ℕ) (b : M) : K :=
  if b.1.val % 3 = 0 ∧ b.2.val % 3 = 0 then
    (⟨(b.1.val/3 : ℕ),(b.2.val/3 : ℕ)⟩ : K)^k else 0

def threePos (x : Fin 3 × Fin 3) : M := (3*x.1.val,3*x.2.val)

theorem val_three_mul : ∀ x : Fin 3, ((3*x.val : ZMod 9)).val = 3*x.val := by decide

theorem threePos_inj : Function.Injective threePos := by
  intro x y he
  have H := congrArg (fun z : M => z.1.val) he
  have K := congrArg (fun z : M => z.2.val) he
  change ((3*x.1.val : ZMod 9)).val = ((3*y.1.val : ZMod 9)).val at H
  change ((3*x.2.val : ZMod 9)).val = ((3*y.2.val : ZMod 9)).val at K
  rw [val_three_mul,val_three_mul] at H K
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem pairModes_expand {R B : Type*} [CommSemiring R] [Fintype B] (χ : B→R)
    (u : AddMonoidAlgebra R B) :
    pairModes χ u = ∑ b : B, u.coeff b * χ b := by
  classical
  unfold pairModes
  change u.coeff.sum (fun b c => c*χ b) = _
  rw [Finsupp.sum_fintype _ _ (by simp)]

theorem test9_at (k : ℕ) (xy : Fin 3 × Fin 3) :
    test9 k (threePos xy) = (eta xy.1 xy.2)^k := by
  unfold test9 threePos eta
  simp only [val_three_mul]
  simp

theorem pair_quotient_moment (k : ℕ) :
    pairModes (test9 k) (num9K*den9K^8) = moment k := by
  classical
  rw [pairModes_expand]
  let P (b : M) : Prop := b.1.val%3=0 ∧ b.2.val%3=0
  let W := num9K*den9K^8
  let g (b : M) : K := W.coeff b * (⟨(b.1.val/3 : ℕ),(b.2.val/3 : ℕ)⟩ : K)^k
  have E (b : M) : W.coeff b * test9 k b = if P b then g b else 0 := by
    unfold test9 P g
    split_ifs <;> simp
  change (∑ b : M, W.coeff b*test9 k b) = _
  rw [sum_congr rfl (fun b _ => E b), ← sum_filter]
  unfold moment
  rw [← Fintype.sum_prod_type (fun xy : Fin 3 × Fin 3 => nilCoefficient xy.1 xy.2 * eta xy.1 xy.2 ^ k)]
  symm
  apply Finset.sum_bij (fun xy _ => threePos xy)
  · intro xy _
    simp [P,threePos,val_three_mul]
  · intro a _ b _ h
    exact threePos_inj h
  · intro b hb
    have H := (mem_filter.mp hb).2
    have H1 : b.1.val < 9 := b.1.val_lt
    have H2 : b.2.val < 9 := b.2.val_lt
    rcases H with ⟨hb1,hb2⟩
    refine ⟨(⟨b.1.val/3,by omega⟩,⟨b.2.val/3,by omega⟩),mem_univ _,?_⟩
    apply Prod.ext
    · apply ZMod.val_injective 9
      change ((3 : ZMod 9)*((b.1.val/3 : ℕ) : ZMod 9)).val = _
      rw [show ((3 : ZMod 9)*((b.1.val/3 : ℕ) : ZMod 9)).val = 3*(b.1.val/3) from val_three_mul ⟨_,by omega⟩]
      omega
    · apply ZMod.val_injective 9
      change ((3 : ZMod 9)*((b.2.val/3 : ℕ) : ZMod 9)).val = _
      rw [show ((3 : ZMod 9)*((b.2.val/3 : ℕ) : ZMod 9)).val = 3*(b.2.val/3) from val_three_mul ⟨_,by omega⟩]
      omega
  · intro xy _
    change _ = W.coeff (threePos xy) * _
    rw [show W.coeff (threePos xy) = nilCoefficient xy.1 xy.2 from num_den9K_coeff _ _]
    simp [threePos,val_three_mul,eta]

#print axioms pair_quotient_moment
end APEX.PXP.ThreeNilpotentCertificate
