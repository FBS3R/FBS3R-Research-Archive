import APEX.PXP.BalaPathCount

namespace APEX.PXP.BalaFirstCut
open Finset BalaDescentCuts

def legalCuts (a z : ℕ) : Finset ℕ :=
  (range z).filter (fun b => a < b ∧ (b % 4 = 0 ∨ b % 4 = 3))

@[simp] theorem mem_legalCuts {a z b : ℕ} :
    b ∈ legalCuts a z ↔ b < z ∧ a < b ∧ (b % 4 = 0 ∨ b % 4 = 3) := by
  simp [legalCuts]

theorem legalCuts_suffix {a z b : ℕ} (h : a ≤ b) :
    (legalCuts a z).filter (b < ·) = legalCuts b z := by
  ext u
  simp only [mem_filter, mem_legalCuts]
  constructor
  · exact fun ⟨⟨h₁,_,h₃⟩,h₂⟩ => ⟨h₁,h₂,h₃⟩
  · exact fun ⟨h₁,h₂,h₃⟩ => ⟨⟨h₁,h.trans_lt h₂,h₃⟩,h₂⟩

theorem legalCuts_translate (k a z : ℕ) (hk : k % 4 = 0) :
    legalCuts (k+a) (k+z) = (legalCuts a z).map (translateCut k) := by
  ext u
  simp only [mem_legalCuts, mem_map]
  constructor
  · intro ⟨hu,ha,hr⟩
    refine ⟨u-k, ⟨by omega, by omega, ?_⟩, ?_⟩
    · have h : (u-k)%4 = u%4 := by omega
      simpa only [h] using hr
    · change k+(u-k) = u
      omega
  · rintro ⟨v,⟨h₁,h₂,h₃⟩,hv⟩
    change k+v = u at hv
    subst u
    refine ⟨by omega, by omega, ?_⟩
    have H : (k+v)%4 = v%4 := by omega
    simpa only [H] using h₃

theorem legalCuts_bala (n : ℕ) :
    legalCuts 0 (4*n+3) = (balaCuts n).map (cutPosition (4*n+2)) := by
  ext u
  simp only [mem_legalCuts, mem_map]
  constructor
  · intro ⟨h₁,h₂,h₃⟩
    refine ⟨⟨u-1, by omega⟩, ?_, ?_⟩
    · simp [balaCuts]
      omega
    · change u-1+1 = u
      omega
  · rintro ⟨i,hi,h⟩
    have H := i.isLt
    change i.val+1 = u at h
    simp [balaCuts] at hi
    omega

noncomputable def residuePath (a z : ℕ) : ℚ := pathSum a z (legalCuts a z)

theorem residuePath_first (a z : ℕ) :
    residuePath a z = (((z-a).factorial : ℚ))⁻¹ -
      ∑ b ∈ legalCuts a z, (((b-a).factorial : ℚ))⁻¹ * residuePath b z := by
  unfold residuePath
  rw [pathSum_first]
  congr 1
  apply sum_congr rfl
  intro b hb
  rw [legalCuts_suffix (mem_legalCuts.mp hb).2.1.le]

theorem residuePath_translate (k a z : ℕ) (hk : k % 4 = 0) :
    residuePath (k+a) (k+z) = residuePath a z := by
  simp only [residuePath, legalCuts_translate k a z hk, pathSum_translate]

theorem bala_permutation_residuePath (n : ℕ) :
    (permutationCount n : ℚ) / (4*n+3).factorial = residuePath 0 (4*n+3) := by
  rw [residuePath, legalCuts_bala]
  exact bala_permutation_pathSum n

#print axioms residuePath_first
#print axioms residuePath_translate
#print axioms bala_permutation_residuePath
end APEX.PXP.BalaFirstCut
