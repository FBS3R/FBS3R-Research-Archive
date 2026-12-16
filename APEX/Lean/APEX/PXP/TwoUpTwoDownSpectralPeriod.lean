import APEX.PXP.TwoUpTwoDownPeriod

/-! APEX-PXP-16: candidate sharp spectral period modulo 1000.
Do not add to certified registry before the new build and axiom audit pass. -/

namespace APEX.PXP.TwoUpTwoDown

def spectralQ (n : ℕ) : ℤ := ((n : ℤ) + 1) * P n

def spectralC (n : ℕ) : ℤ :=
  (APEX.PXP.TopCoefficient.chainCount (2 * n + 2) : ℤ)

lemma spectralQ_shift_factor (n T : ℕ) :
    spectralQ n - spectralQ (n + T) =
      -(T : ℤ) * (1 + 10 * (20 * (3 * (n : ℤ)^2 + 3 * (n : ℤ) * (T : ℤ) + (T : ℤ)^2)
        + 7 * (2 * (n : ℤ) + (T : ℤ)) - 13)) := by
  simp only [spectralQ, P, Nat.cast_add]
  ring

theorem spectralQ_shift_iff (n T : ℕ) :
    spectralQ (n + T) ≡ spectralQ n [ZMOD 250] ↔ T % 250 = 0 := by
  let k : ℤ := 20 * (3 * (n : ℤ)^2 + 3 * (n : ℤ) * (T : ℤ) + (T : ℤ)^2)
    + 7 * (2 * (n : ℤ) + (T : ℤ)) - 13
  have hf : spectralQ n - spectralQ (n + T) = -(T : ℤ) * (1 + 10*k) :=
    spectralQ_shift_factor n T
  rw [Int.modEq_iff_dvd, hf]
  constructor
  · rintro ⟨w, hw⟩
    have hc : (T : ℤ) = 250 * (-w * (1 - 10*k + 100*k^2) - 4*(T : ℤ)*k^3) := by
      linear_combination -(1 - 10*k + 100*k^2) * hw
    omega
  · intro h
    let d : ℤ := (T : ℤ) / 250
    have hd : (T : ℤ) = 250*d := by
      dsimp [d]
      omega
    refine ⟨-d*(1+10*k), ?_⟩
    rw [hd]
    ring

lemma spectralC_mod (n : ℕ) : spectralC n ≡ 4 * spectralQ n [ZMOD 1000] := by
  obtain ⟨z, hz, hm⟩ := pxp_even_mod_1000 n
  change z ≡ P n [ZMOD 1000] at hm
  rw [Int.modEq_iff_dvd] at hm ⊢
  obtain ⟨w, hw⟩ := hm
  change spectralC n = 4 * (n + 1) * z at hz
  rw [hz]
  refine ⟨((n : ℤ)+1)*w, ?_⟩
  simp only [spectralQ, Nat.cast_add, Nat.cast_one]
  linear_combination 4*((n : ℤ)+1)*hw

lemma four_mod_iff (x y : ℤ) : 4*x ≡ 4*y [ZMOD 1000] ↔ x ≡ y [ZMOD 250] := by
  simp only [Int.modEq_iff_dvd]
  constructor <;> rintro ⟨w, hw⟩ <;> exact ⟨w, by linarith⟩

/-- A single collision of spectral residues occurs exactly at shifts divisible by 250. -/
theorem spectralC_shift_iff (n T : ℕ) :
    spectralC (n + T) ≡ spectralC n [ZMOD 1000] ↔ T % 250 = 0 := by
  constructor
  · intro h
    have hq := (spectralC_mod (n + T)).symm.trans (h.trans (spectralC_mod n))
    exact (spectralQ_shift_iff n T).mp ((four_mod_iff _ _).mp hq)
  · intro h
    have hq := (four_mod_iff _ _).mpr ((spectralQ_shift_iff n T).mpr h)
    exact (spectralC_mod (n + T)).trans (hq.trans (spectralC_mod n).symm)

#print axioms spectralC_shift_iff
end APEX.PXP.TwoUpTwoDown
