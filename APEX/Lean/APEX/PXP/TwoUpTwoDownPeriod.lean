import APEX.PXP.TwoUpTwoDown

/-!
APEX-PXP-16: candidate formalization of exact period modulo 1000.
Not accepted into the certified registry until compilation and axiom audit succeed.
-/

namespace APEX.PXP.TwoUpTwoDown

theorem P_shift_100 (n : ℕ) : P (n + 100) ≡ P n [ZMOD 1000] := by
  rw [Int.modEq_iff_dvd]
  refine ⟨-(40 * (n : ℤ) + 1987), ?_⟩
  simp only [P, Nat.cast_add, Nat.cast_ofNat]
  ring

theorem P_shift_requires_100 (n T : ℕ)
    (h : P (n + T) ≡ P n [ZMOD 1000]) : T % 100 = 0 := by
  rw [Int.modEq_iff_dvd] at h
  obtain ⟨w, hw⟩ := h
  have hdiff : P n - P (n + T) =
      130 * (T : ℤ) - 100 * (4 * (n : ℤ) * (T : ℤ) + 2 * (T : ℤ)^2) := by
    simp only [P, Nat.cast_add]
    ring
  rw [hdiff] at hw
  have h10 : (T : ℤ) % 10 = 0 := by omega
  let k : ℤ := (T : ℤ) / 10
  have hk : (T : ℤ) = 10 * k := by
    dsimp [k]
    omega
  have hdiff2 : P n - P (n + T) =
      1300 * k - 1000 * (4 * (n : ℤ) * k + 20 * k^2) := by
    simp only [P, Nat.cast_add]
    rw [hk]
    ring
  have hw2 : P n - P (n + T) = 1000 * w := by
    rw [hdiff]
    exact hw
  rw [hdiff2] at hw2
  have hk10 : k % 10 = 0 := by omega
  have h100 : (T : ℤ) % 100 = 0 := by omega
  omega

/-- The coefficient sequence has pure period 100 modulo 1000. -/
theorem bala_shift_100 (n : ℕ) :
    ∃ x y : ℤ, seq udEGF n = (x : ℚ) ∧
      seq udEGF (n + 100) = (y : ℚ) ∧ y ≡ x [ZMOD 1000] := by
  obtain ⟨x, hx, hxm⟩ := bala_mod_1000 n
  obtain ⟨y, hy, hym⟩ := bala_mod_1000 (n + 100)
  change x ≡ P n [ZMOD 1000] at hxm
  change y ≡ P (n + 100) [ZMOD 1000] at hym
  exact ⟨x, y, hx, hy, hym.trans ((P_shift_100 n).trans hxm.symm)⟩

/-- Even a single matching pair at shift T implies T is a multiple of 100. -/
theorem bala_shift_requires_100 (n T : ℕ) (x y : ℤ)
    (hx : seq udEGF n = (x : ℚ))
    (hy : seq udEGF (n + T) = (y : ℚ))
    (hm : y ≡ x [ZMOD 1000]) : T % 100 = 0 := by
  obtain ⟨a, ha, ham⟩ := bala_mod_1000 n
  obtain ⟨b, hb, hbm⟩ := bala_mod_1000 (n + T)
  change a ≡ P n [ZMOD 1000] at ham
  change b ≡ P (n + T) [ZMOD 1000] at hbm
  have ex : x = a := by exact_mod_cast hx.symm.trans ha
  have ey : y = b := by exact_mod_cast hy.symm.trans hb
  rw [ex, ey] at hm
  exact P_shift_requires_100 n T (hbm.symm.trans (hm.trans ham))

#print axioms bala_shift_100
#print axioms bala_shift_requires_100

end APEX.PXP.TwoUpTwoDown
