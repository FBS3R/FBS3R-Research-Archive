import APEX.PXP.BalaDescentCuts
namespace APEX.PXP.BalaDescentCuts
def balaCutEquiv (n : ℕ) : Fin (2*n) ≃ ↥(balaCuts n) where
  toFun k := ⟨⟨4*(k.val/2)+k.val%2+2, by have := k.isLt; omega⟩, by
    simp [balaCuts]
    omega⟩
  invFun j := ⟨2*(j.val.val/4)+(j.val.val%4-2), by
    have H := j.val.isLt
    have hj := j.property
    simp [balaCuts] at hj
    omega⟩
  left_inv k := by
    apply Fin.ext
    dsimp
    omega
  right_inv j := by
    apply Subtype.ext
    apply Fin.ext
    dsimp
    have hj := j.property
    simp [balaCuts] at hj
    omega

theorem balaCuts_card (n : ℕ) : (balaCuts n).card = 2*n := by
  simpa only [Fintype.card_fin, Fintype.card_coe] using
    (Fintype.card_congr (balaCutEquiv n)).symm

theorem balaCuts_sign {R : Type*} [Ring R] (n : ℕ) (t : Finset (Fin (4*n+2)))
    (ht : t ⊆ balaCuts n) : (-1 : R)^t.card = (-1 : R)^((balaCuts n \ t).card) := by
  have H := Finset.card_sdiff_of_subset ht
  rw [balaCuts_card] at H
  have hb : t.card ≤ 2*n := (balaCuts_card n) ▸ Finset.card_le_card ht
  have h : t.card % 2 = (balaCuts n \ t).card % 2 := by omega
  calc
    (-1 : R)^t.card = (-1 : R)^(t.card % 2) := neg_one_pow_eq_pow_mod_two _
    _ = (-1 : R)^((balaCuts n \ t).card % 2) := by rw [h]
    _ = _ := (neg_one_pow_eq_pow_mod_two _).symm

#print axioms balaCuts_card
#print axioms balaCuts_sign
end APEX.PXP.BalaDescentCuts
