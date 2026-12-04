import APEX.AKLT.GroundSpace
import Mathlib.Algebra.BigOperators.Field

/-!
# AKLT spin-1 chain: certified local gap of the 4-site open block

`h₄ = P₂(0,1) + P₂(1,2) + P₂(2,3)` on four spin-1 sites (81-dimensional).
Numerically its smallest positive eigenvalue is `Δ₄ ≈ 0.44896`. We prove the exact operator
inequality `h₄² ≥ (2/5)·h₄` (i.e. `Δ₄ ≥ 2/5 > 1/3`), in two steps:

* `sos4` (exact rational certificate): writing `6h₄` on a 4-site wave function `y` as `G4 y`
  (explicit integer table `tab` of `6P₂`), the quadratic form
  `5‖G4 y‖² − 12⟨y, G4 y⟩` equals an explicit sum of 77 squares of rational linear forms with
  positive rational weights (an `LDLᵀ` decomposition sector by sector of total `S^z`,
  generated offline and checked here by `ring`). Hence `quad4_nonneg`.
* `local_gap` (tensor extension): for any chain length `L` and any four pairwise distinct sites
  `s₀,s₁,s₂,s₃`, the operator `h = P₂(s₀,s₁) + P₂(s₁,s₂) + P₂(s₂,s₃)` on `ℝ^{3^L}` satisfies
  `(2/5)·⟨ψ, hψ⟩ ≤ ⟨hψ, hψ⟩` for all `ψ`. The proof slices `ψ` along the other sites via the
  involution `(σ, w) ↦ (σ[s ↦ w], σ|_s)` of `Cfg L × (Fin 3)⁴`.
* `open4_gap`: the special case `L = 4` (the open chain `H 4` of `APEX.AKLT.Chain`).
-/

namespace APEX.AKLT.Gap

open APEX.AKLT.Chain APEX.AKLT.GroundSpace BigOperators

/-- `6 h₄` acting on a 4-site wave function `y`. -/
noncomputable def G4 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (a b c d : Fin 3) : ℝ :=
  ∑ p, ∑ q, ((tab a b p q : ℝ) * y p q c d + (tab b c p q : ℝ) * y a p q d +
    (tab c d p q : ℝ) * y a b p q)

/-! ### Entries of the bond table -/

@[simp] lemma tab_0000 : tab 0 0 0 0 = 6 := rfl
@[simp] lemma tab_0001 : tab 0 0 0 1 = 0 := rfl
@[simp] lemma tab_0002 : tab 0 0 0 2 = 0 := rfl
@[simp] lemma tab_0010 : tab 0 0 1 0 = 0 := rfl
@[simp] lemma tab_0011 : tab 0 0 1 1 = 0 := rfl
@[simp] lemma tab_0012 : tab 0 0 1 2 = 0 := rfl
@[simp] lemma tab_0020 : tab 0 0 2 0 = 0 := rfl
@[simp] lemma tab_0021 : tab 0 0 2 1 = 0 := rfl
@[simp] lemma tab_0022 : tab 0 0 2 2 = 0 := rfl
@[simp] lemma tab_0100 : tab 0 1 0 0 = 0 := rfl
@[simp] lemma tab_0101 : tab 0 1 0 1 = 3 := rfl
@[simp] lemma tab_0102 : tab 0 1 0 2 = 0 := rfl
@[simp] lemma tab_0110 : tab 0 1 1 0 = 3 := rfl
@[simp] lemma tab_0111 : tab 0 1 1 1 = 0 := rfl
@[simp] lemma tab_0112 : tab 0 1 1 2 = 0 := rfl
@[simp] lemma tab_0120 : tab 0 1 2 0 = 0 := rfl
@[simp] lemma tab_0121 : tab 0 1 2 1 = 0 := rfl
@[simp] lemma tab_0122 : tab 0 1 2 2 = 0 := rfl
@[simp] lemma tab_0200 : tab 0 2 0 0 = 0 := rfl
@[simp] lemma tab_0201 : tab 0 2 0 1 = 0 := rfl
@[simp] lemma tab_0202 : tab 0 2 0 2 = 1 := rfl
@[simp] lemma tab_0210 : tab 0 2 1 0 = 0 := rfl
@[simp] lemma tab_0211 : tab 0 2 1 1 = 2 := rfl
@[simp] lemma tab_0212 : tab 0 2 1 2 = 0 := rfl
@[simp] lemma tab_0220 : tab 0 2 2 0 = 1 := rfl
@[simp] lemma tab_0221 : tab 0 2 2 1 = 0 := rfl
@[simp] lemma tab_0222 : tab 0 2 2 2 = 0 := rfl
@[simp] lemma tab_1000 : tab 1 0 0 0 = 0 := rfl
@[simp] lemma tab_1001 : tab 1 0 0 1 = 3 := rfl
@[simp] lemma tab_1002 : tab 1 0 0 2 = 0 := rfl
@[simp] lemma tab_1010 : tab 1 0 1 0 = 3 := rfl
@[simp] lemma tab_1011 : tab 1 0 1 1 = 0 := rfl
@[simp] lemma tab_1012 : tab 1 0 1 2 = 0 := rfl
@[simp] lemma tab_1020 : tab 1 0 2 0 = 0 := rfl
@[simp] lemma tab_1021 : tab 1 0 2 1 = 0 := rfl
@[simp] lemma tab_1022 : tab 1 0 2 2 = 0 := rfl
@[simp] lemma tab_1100 : tab 1 1 0 0 = 0 := rfl
@[simp] lemma tab_1101 : tab 1 1 0 1 = 0 := rfl
@[simp] lemma tab_1102 : tab 1 1 0 2 = 2 := rfl
@[simp] lemma tab_1110 : tab 1 1 1 0 = 0 := rfl
@[simp] lemma tab_1111 : tab 1 1 1 1 = 4 := rfl
@[simp] lemma tab_1112 : tab 1 1 1 2 = 0 := rfl
@[simp] lemma tab_1120 : tab 1 1 2 0 = 2 := rfl
@[simp] lemma tab_1121 : tab 1 1 2 1 = 0 := rfl
@[simp] lemma tab_1122 : tab 1 1 2 2 = 0 := rfl
@[simp] lemma tab_1200 : tab 1 2 0 0 = 0 := rfl
@[simp] lemma tab_1201 : tab 1 2 0 1 = 0 := rfl
@[simp] lemma tab_1202 : tab 1 2 0 2 = 0 := rfl
@[simp] lemma tab_1210 : tab 1 2 1 0 = 0 := rfl
@[simp] lemma tab_1211 : tab 1 2 1 1 = 0 := rfl
@[simp] lemma tab_1212 : tab 1 2 1 2 = 3 := rfl
@[simp] lemma tab_1220 : tab 1 2 2 0 = 0 := rfl
@[simp] lemma tab_1221 : tab 1 2 2 1 = 3 := rfl
@[simp] lemma tab_1222 : tab 1 2 2 2 = 0 := rfl
@[simp] lemma tab_2000 : tab 2 0 0 0 = 0 := rfl
@[simp] lemma tab_2001 : tab 2 0 0 1 = 0 := rfl
@[simp] lemma tab_2002 : tab 2 0 0 2 = 1 := rfl
@[simp] lemma tab_2010 : tab 2 0 1 0 = 0 := rfl
@[simp] lemma tab_2011 : tab 2 0 1 1 = 2 := rfl
@[simp] lemma tab_2012 : tab 2 0 1 2 = 0 := rfl
@[simp] lemma tab_2020 : tab 2 0 2 0 = 1 := rfl
@[simp] lemma tab_2021 : tab 2 0 2 1 = 0 := rfl
@[simp] lemma tab_2022 : tab 2 0 2 2 = 0 := rfl
@[simp] lemma tab_2100 : tab 2 1 0 0 = 0 := rfl
@[simp] lemma tab_2101 : tab 2 1 0 1 = 0 := rfl
@[simp] lemma tab_2102 : tab 2 1 0 2 = 0 := rfl
@[simp] lemma tab_2110 : tab 2 1 1 0 = 0 := rfl
@[simp] lemma tab_2111 : tab 2 1 1 1 = 0 := rfl
@[simp] lemma tab_2112 : tab 2 1 1 2 = 3 := rfl
@[simp] lemma tab_2120 : tab 2 1 2 0 = 0 := rfl
@[simp] lemma tab_2121 : tab 2 1 2 1 = 3 := rfl
@[simp] lemma tab_2122 : tab 2 1 2 2 = 0 := rfl
@[simp] lemma tab_2200 : tab 2 2 0 0 = 0 := rfl
@[simp] lemma tab_2201 : tab 2 2 0 1 = 0 := rfl
@[simp] lemma tab_2202 : tab 2 2 0 2 = 0 := rfl
@[simp] lemma tab_2210 : tab 2 2 1 0 = 0 := rfl
@[simp] lemma tab_2211 : tab 2 2 1 1 = 0 := rfl
@[simp] lemma tab_2212 : tab 2 2 1 2 = 0 := rfl
@[simp] lemma tab_2220 : tab 2 2 2 0 = 0 := rfl
@[simp] lemma tab_2221 : tab 2 2 2 1 = 0 := rfl
@[simp] lemma tab_2222 : tab 2 2 2 2 = 6 := rfl

/-! ### Explicit form of `6 h₄` -/

lemma G4_0000 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 0 0 0 0 = 18 * y 0 0 0 0 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_0001 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 0 0 0 1 = 15 * y 0 0 0 1 + 3 * y 0 0 1 0 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_0002 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 0 0 0 2 = 13 * y 0 0 0 2 + 2 * y 0 0 1 1 + y 0 0 2 0 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_0010 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 0 0 1 0 = 3 * y 0 0 0 1 + 12 * y 0 0 1 0 + 3 * y 0 1 0 0 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_0011 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 0 0 1 1 = 2 * y 0 0 0 2 + 13 * y 0 0 1 1 + 2 * y 0 0 2 0 + 3 * y 0 1 0 1 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_0012 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 0 0 1 2 = 12 * y 0 0 1 2 + 3 * y 0 0 2 1 + 3 * y 0 1 0 2 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_0020 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 0 0 2 0 = y 0 0 0 2 + 2 * y 0 0 1 1 + 8 * y 0 0 2 0 + 2 * y 0 1 1 0 + y 0 2 0 0 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_0021 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 0 0 2 1 = 3 * y 0 0 1 2 + 10 * y 0 0 2 1 + 2 * y 0 1 1 1 + y 0 2 0 1 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_0022 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 0 0 2 2 = 13 * y 0 0 2 2 + 2 * y 0 1 1 2 + y 0 2 0 2 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_0100 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 0 1 0 0 = 3 * y 0 0 1 0 + 12 * y 0 1 0 0 + 3 * y 1 0 0 0 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_0101 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 0 1 0 1 = 3 * y 0 0 1 1 + 9 * y 0 1 0 1 + 3 * y 0 1 1 0 + 3 * y 1 0 0 1 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_0102 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 0 1 0 2 = 3 * y 0 0 1 2 + 7 * y 0 1 0 2 + 2 * y 0 1 1 1 + y 0 1 2 0 + 3 * y 1 0 0 2 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_0110 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 0 1 1 0 = 2 * y 0 0 2 0 + 3 * y 0 1 0 1 + 10 * y 0 1 1 0 + 2 * y 0 2 0 0 + 3 * y 1 0 1 0 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_0111 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 0 1 1 1 = 2 * y 0 0 2 1 + 2 * y 0 1 0 2 + 11 * y 0 1 1 1 + 2 * y 0 1 2 0 + 2 * y 0 2 0 1 + 3 * y 1 0 1 1 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_0112 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 0 1 1 2 = 2 * y 0 0 2 2 + 10 * y 0 1 1 2 + 3 * y 0 1 2 1 + 2 * y 0 2 0 2 + 3 * y 1 0 1 2 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_0120 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 0 1 2 0 = y 0 1 0 2 + 2 * y 0 1 1 1 + 7 * y 0 1 2 0 + 3 * y 0 2 1 0 + 3 * y 1 0 2 0 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_0121 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 0 1 2 1 = 3 * y 0 1 1 2 + 9 * y 0 1 2 1 + 3 * y 0 2 1 1 + 3 * y 1 0 2 1 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_0122 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 0 1 2 2 = 12 * y 0 1 2 2 + 3 * y 0 2 1 2 + 3 * y 1 0 2 2 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_0200 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 0 2 0 0 = y 0 0 2 0 + 2 * y 0 1 1 0 + 8 * y 0 2 0 0 + 2 * y 1 1 0 0 + y 2 0 0 0 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_0201 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 0 2 0 1 = y 0 0 2 1 + 2 * y 0 1 1 1 + 5 * y 0 2 0 1 + 3 * y 0 2 1 0 + 2 * y 1 1 0 1 + y 2 0 0 1 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_0202 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 0 2 0 2 = y 0 0 2 2 + 2 * y 0 1 1 2 + 3 * y 0 2 0 2 + 2 * y 0 2 1 1 + y 0 2 2 0 + 2 * y 1 1 0 2 + y 2 0 0 2 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_0210 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 0 2 1 0 = 3 * y 0 1 2 0 + 3 * y 0 2 0 1 + 7 * y 0 2 1 0 + 2 * y 1 1 1 0 + y 2 0 1 0 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_0211 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 0 2 1 1 = 3 * y 0 1 2 1 + 2 * y 0 2 0 2 + 8 * y 0 2 1 1 + 2 * y 0 2 2 0 + 2 * y 1 1 1 1 + y 2 0 1 1 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_0212 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 0 2 1 2 = 3 * y 0 1 2 2 + 7 * y 0 2 1 2 + 3 * y 0 2 2 1 + 2 * y 1 1 1 2 + y 2 0 1 2 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_0220 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 0 2 2 0 = y 0 2 0 2 + 2 * y 0 2 1 1 + 8 * y 0 2 2 0 + 2 * y 1 1 2 0 + y 2 0 2 0 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_0221 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 0 2 2 1 = 3 * y 0 2 1 2 + 10 * y 0 2 2 1 + 2 * y 1 1 2 1 + y 2 0 2 1 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_0222 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 0 2 2 2 = 13 * y 0 2 2 2 + 2 * y 1 1 2 2 + y 2 0 2 2 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_1000 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 1 0 0 0 = 3 * y 0 1 0 0 + 15 * y 1 0 0 0 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_1001 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 1 0 0 1 = 3 * y 0 1 0 1 + 12 * y 1 0 0 1 + 3 * y 1 0 1 0 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_1002 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 1 0 0 2 = 3 * y 0 1 0 2 + 10 * y 1 0 0 2 + 2 * y 1 0 1 1 + y 1 0 2 0 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_1010 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 1 0 1 0 = 3 * y 0 1 1 0 + 3 * y 1 0 0 1 + 9 * y 1 0 1 0 + 3 * y 1 1 0 0 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_1011 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 1 0 1 1 = 3 * y 0 1 1 1 + 2 * y 1 0 0 2 + 10 * y 1 0 1 1 + 2 * y 1 0 2 0 + 3 * y 1 1 0 1 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_1012 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 1 0 1 2 = 3 * y 0 1 1 2 + 9 * y 1 0 1 2 + 3 * y 1 0 2 1 + 3 * y 1 1 0 2 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_1020 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 1 0 2 0 = 3 * y 0 1 2 0 + y 1 0 0 2 + 2 * y 1 0 1 1 + 5 * y 1 0 2 0 + 2 * y 1 1 1 0 + y 1 2 0 0 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_1021 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 1 0 2 1 = 3 * y 0 1 2 1 + 3 * y 1 0 1 2 + 7 * y 1 0 2 1 + 2 * y 1 1 1 1 + y 1 2 0 1 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_1022 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 1 0 2 2 = 3 * y 0 1 2 2 + 10 * y 1 0 2 2 + 2 * y 1 1 1 2 + y 1 2 0 2 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_1100 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 1 1 0 0 = 2 * y 0 2 0 0 + 3 * y 1 0 1 0 + 13 * y 1 1 0 0 + 2 * y 2 0 0 0 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_1101 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 1 1 0 1 = 2 * y 0 2 0 1 + 3 * y 1 0 1 1 + 10 * y 1 1 0 1 + 3 * y 1 1 1 0 + 2 * y 2 0 0 1 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_1102 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 1 1 0 2 = 2 * y 0 2 0 2 + 3 * y 1 0 1 2 + 8 * y 1 1 0 2 + 2 * y 1 1 1 1 + y 1 1 2 0 + 2 * y 2 0 0 2 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_1110 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 1 1 1 0 = 2 * y 0 2 1 0 + 2 * y 1 0 2 0 + 3 * y 1 1 0 1 + 11 * y 1 1 1 0 + 2 * y 1 2 0 0 + 2 * y 2 0 1 0 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_1111 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 1 1 1 1 = 2 * y 0 2 1 1 + 2 * y 1 0 2 1 + 2 * y 1 1 0 2 + 12 * y 1 1 1 1 + 2 * y 1 1 2 0 + 2 * y 1 2 0 1 + 2 * y 2 0 1 1 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_1112 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 1 1 1 2 = 2 * y 0 2 1 2 + 2 * y 1 0 2 2 + 11 * y 1 1 1 2 + 3 * y 1 1 2 1 + 2 * y 1 2 0 2 + 2 * y 2 0 1 2 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_1120 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 1 1 2 0 = 2 * y 0 2 2 0 + y 1 1 0 2 + 2 * y 1 1 1 1 + 8 * y 1 1 2 0 + 3 * y 1 2 1 0 + 2 * y 2 0 2 0 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_1121 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 1 1 2 1 = 2 * y 0 2 2 1 + 3 * y 1 1 1 2 + 10 * y 1 1 2 1 + 3 * y 1 2 1 1 + 2 * y 2 0 2 1 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_1122 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 1 1 2 2 = 2 * y 0 2 2 2 + 13 * y 1 1 2 2 + 3 * y 1 2 1 2 + 2 * y 2 0 2 2 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_1200 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 1 2 0 0 = y 1 0 2 0 + 2 * y 1 1 1 0 + 10 * y 1 2 0 0 + 3 * y 2 1 0 0 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_1201 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 1 2 0 1 = y 1 0 2 1 + 2 * y 1 1 1 1 + 7 * y 1 2 0 1 + 3 * y 1 2 1 0 + 3 * y 2 1 0 1 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_1202 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 1 2 0 2 = y 1 0 2 2 + 2 * y 1 1 1 2 + 5 * y 1 2 0 2 + 2 * y 1 2 1 1 + y 1 2 2 0 + 3 * y 2 1 0 2 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_1210 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 1 2 1 0 = 3 * y 1 1 2 0 + 3 * y 1 2 0 1 + 9 * y 1 2 1 0 + 3 * y 2 1 1 0 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_1211 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 1 2 1 1 = 3 * y 1 1 2 1 + 2 * y 1 2 0 2 + 10 * y 1 2 1 1 + 2 * y 1 2 2 0 + 3 * y 2 1 1 1 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_1212 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 1 2 1 2 = 3 * y 1 1 2 2 + 9 * y 1 2 1 2 + 3 * y 1 2 2 1 + 3 * y 2 1 1 2 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_1220 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 1 2 2 0 = y 1 2 0 2 + 2 * y 1 2 1 1 + 10 * y 1 2 2 0 + 3 * y 2 1 2 0 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_1221 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 1 2 2 1 = 3 * y 1 2 1 2 + 12 * y 1 2 2 1 + 3 * y 2 1 2 1 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_1222 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 1 2 2 2 = 15 * y 1 2 2 2 + 3 * y 2 1 2 2 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_2000 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 2 0 0 0 = y 0 2 0 0 + 2 * y 1 1 0 0 + 13 * y 2 0 0 0 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_2001 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 2 0 0 1 = y 0 2 0 1 + 2 * y 1 1 0 1 + 10 * y 2 0 0 1 + 3 * y 2 0 1 0 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_2002 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 2 0 0 2 = y 0 2 0 2 + 2 * y 1 1 0 2 + 8 * y 2 0 0 2 + 2 * y 2 0 1 1 + y 2 0 2 0 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_2010 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 2 0 1 0 = y 0 2 1 0 + 2 * y 1 1 1 0 + 3 * y 2 0 0 1 + 7 * y 2 0 1 0 + 3 * y 2 1 0 0 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_2011 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 2 0 1 1 = y 0 2 1 1 + 2 * y 1 1 1 1 + 2 * y 2 0 0 2 + 8 * y 2 0 1 1 + 2 * y 2 0 2 0 + 3 * y 2 1 0 1 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_2012 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 2 0 1 2 = y 0 2 1 2 + 2 * y 1 1 1 2 + 7 * y 2 0 1 2 + 3 * y 2 0 2 1 + 3 * y 2 1 0 2 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_2020 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 2 0 2 0 = y 0 2 2 0 + 2 * y 1 1 2 0 + y 2 0 0 2 + 2 * y 2 0 1 1 + 3 * y 2 0 2 0 + 2 * y 2 1 1 0 + y 2 2 0 0 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_2021 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 2 0 2 1 = y 0 2 2 1 + 2 * y 1 1 2 1 + 3 * y 2 0 1 2 + 5 * y 2 0 2 1 + 2 * y 2 1 1 1 + y 2 2 0 1 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_2022 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 2 0 2 2 = y 0 2 2 2 + 2 * y 1 1 2 2 + 8 * y 2 0 2 2 + 2 * y 2 1 1 2 + y 2 2 0 2 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_2100 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 2 1 0 0 = 3 * y 1 2 0 0 + 3 * y 2 0 1 0 + 12 * y 2 1 0 0 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_2101 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 2 1 0 1 = 3 * y 1 2 0 1 + 3 * y 2 0 1 1 + 9 * y 2 1 0 1 + 3 * y 2 1 1 0 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_2102 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 2 1 0 2 = 3 * y 1 2 0 2 + 3 * y 2 0 1 2 + 7 * y 2 1 0 2 + 2 * y 2 1 1 1 + y 2 1 2 0 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_2110 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 2 1 1 0 = 3 * y 1 2 1 0 + 2 * y 2 0 2 0 + 3 * y 2 1 0 1 + 10 * y 2 1 1 0 + 2 * y 2 2 0 0 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_2111 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 2 1 1 1 = 3 * y 1 2 1 1 + 2 * y 2 0 2 1 + 2 * y 2 1 0 2 + 11 * y 2 1 1 1 + 2 * y 2 1 2 0 + 2 * y 2 2 0 1 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_2112 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 2 1 1 2 = 3 * y 1 2 1 2 + 2 * y 2 0 2 2 + 10 * y 2 1 1 2 + 3 * y 2 1 2 1 + 2 * y 2 2 0 2 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_2120 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 2 1 2 0 = 3 * y 1 2 2 0 + y 2 1 0 2 + 2 * y 2 1 1 1 + 7 * y 2 1 2 0 + 3 * y 2 2 1 0 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_2121 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 2 1 2 1 = 3 * y 1 2 2 1 + 3 * y 2 1 1 2 + 9 * y 2 1 2 1 + 3 * y 2 2 1 1 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_2122 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 2 1 2 2 = 3 * y 1 2 2 2 + 12 * y 2 1 2 2 + 3 * y 2 2 1 2 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_2200 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 2 2 0 0 = y 2 0 2 0 + 2 * y 2 1 1 0 + 13 * y 2 2 0 0 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_2201 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 2 2 0 1 = y 2 0 2 1 + 2 * y 2 1 1 1 + 10 * y 2 2 0 1 + 3 * y 2 2 1 0 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_2202 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 2 2 0 2 = y 2 0 2 2 + 2 * y 2 1 1 2 + 8 * y 2 2 0 2 + 2 * y 2 2 1 1 + y 2 2 2 0 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_2210 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 2 2 1 0 = 3 * y 2 1 2 0 + 3 * y 2 2 0 1 + 12 * y 2 2 1 0 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_2211 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 2 2 1 1 = 3 * y 2 1 2 1 + 2 * y 2 2 0 2 + 13 * y 2 2 1 1 + 2 * y 2 2 2 0 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_2212 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 2 2 1 2 = 3 * y 2 1 2 2 + 12 * y 2 2 1 2 + 3 * y 2 2 2 1 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_2220 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 2 2 2 0 = y 2 2 0 2 + 2 * y 2 2 1 1 + 13 * y 2 2 2 0 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_2221 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 2 2 2 1 = 3 * y 2 2 1 2 + 15 * y 2 2 2 1 := by
  simp [G4, Fin.sum_univ_three]; ring
lemma G4_2222 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    G4 y 2 2 2 2 = 18 * y 2 2 2 2 := by
  simp [G4, Fin.sum_univ_three]; ring
set_option maxHeartbeats 0 in
/-- Exact sum-of-squares certificate for `5 (6h₄)² − 12 (6h₄) = 180 (h₄² − (2/5) h₄)`. -/
theorem sos4 (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    5 * (∑ a, ∑ b, ∑ c, ∑ d, G4 y a b c d ^ 2) - 12 * (∑ a, ∑ b, ∑ c, ∑ d, y a b c d * G4 y a b c d) =
    (1404 : ℝ) * (y 2 2 2 2) ^ 2 +
    (9/110 : ℝ) * (110 * y 1 2 2 2 + 41 * y 2 1 2 2 + 5 * y 2 2 1 2) ^ 2 +
    (9/110 : ℝ) * (5 * y 2 1 2 2 + 41 * y 2 2 1 2 + 110 * y 2 2 2 1) ^ 2 +
    (9/176935 : ℝ) * (3217 * y 2 1 2 2 + 1775 * y 2 2 1 2) ^ 2 +
    (64786176/176935 : ℝ) * (y 2 2 1 2) ^ 2 +
    (1/714 : ℝ) * (714 * y 0 2 2 2 + 246 * y 1 1 2 2 + 30 * y 1 2 1 2 + 113 * y 2 0 2 2 + 10 * y 2 1 1 2 + 5 * y 2 2 0 2) ^ 2 +
    (1/714 : ℝ) * (5 * y 2 0 2 2 + 10 * y 2 1 1 2 + 30 * y 2 1 2 1 + 113 * y 2 2 0 2 + 246 * y 2 2 1 1 + 714 * y 2 2 2 0) ^ 2 +
    (1/9760380 : ℝ) * (82020 * y 1 1 2 2 + 33756 * y 1 2 1 2 + 5355 * y 1 2 2 1 + 18691 * y 2 0 2 2 + 7325 * y 2 1 1 2 + 985 * y 2 2 0 2) ^ 2 +
    (1/9760380 : ℝ) * (5355 * y 1 2 2 1 + 985 * y 2 0 2 2 + 7325 * y 2 1 1 2 + 33756 * y 2 1 2 1 + 18691 * y 2 2 0 2 + 82020 * y 2 2 1 1) ^ 2 +
    (1/548251754 : ℝ) * (237384 * y 1 2 1 2 + 601593 * y 1 2 2 1 - 9838 * y 2 0 2 2 + 74695 * y 2 1 1 2 + 237384 * y 2 1 2 1 - 9838 * y 2 2 0 2) ^ 2 +
    (1/4911463405990 : ℝ) * (19141167 * y 1 2 1 2 + 15132188 * y 2 0 2 2 + 48984580 * y 2 1 1 2 + 19141167 * y 2 1 2 1 + 15132188 * y 2 2 0 2) ^ 2 +
    (27/7198737469924012063490 : ℝ) * (-79491638144 * y 1 2 1 2 + 215009885543 * y 2 0 2 2 - 35131202496 * y 2 1 2 1 + 44450476441 * y 2 2 0 2) ^ 2 +
    (36/9250943136128602088315 : ℝ) * (-18761197537 * y 1 2 1 2 - 72475376353 * y 2 1 2 1 + 206523188184 * y 2 2 0 2) ^ 2 +
    (9/91774094259994704147970 : ℝ) * (1066504096517 * y 1 2 1 2 - 986212666363 * y 2 1 2 1) ^ 2 +
    (17237852206848/1066504096517 : ℝ) * (y 2 1 2 1) ^ 2 +
    (1/74 : ℝ) * (222 * y 0 1 2 2 + 83 * y 0 2 1 2 + 15 * y 0 2 2 1 + 98 * y 1 0 2 2 + 20 * y 1 1 1 2 + 5 * y 1 2 0 2 + 5 * y 2 0 1 2) ^ 2 +
    (1/74 : ℝ) * (15 * y 1 2 2 0 + 5 * y 2 0 2 1 + 5 * y 2 1 0 2 + 20 * y 2 1 1 1 + 83 * y 2 1 2 0 + 98 * y 2 2 0 1 + 222 * y 2 2 1 0) ^ 2 +
    (1/1001590 : ℝ) * (13535 * y 0 2 1 2 + 14961 * y 0 2 2 1 - 3324 * y 1 0 2 2 + 10624 * y 1 1 1 2 + 4440 * y 1 1 2 1 + 1065 * y 1 2 0 2 + 5357 * y 2 0 1 2 + 2220 * y 2 0 2 1 + 1110 * y 2 1 0 2) ^ 2 +
    (1/1001590 : ℝ) * (2220 * y 1 2 0 2 + 4440 * y 1 2 1 1 + 14961 * y 1 2 2 0 + 1110 * y 2 0 1 2 + 1065 * y 2 0 2 1 + 5357 * y 2 1 0 2 + 10624 * y 2 1 1 1 + 13535 * y 2 1 2 0 - 3324 * y 2 2 0 1) ^ 2 +
    (1/87916673710 : ℝ) * (-1390686 * y 0 2 2 1 + 2771584 * y 1 0 2 2 + 6495506 * y 1 1 1 2 + 3138825 * y 1 1 2 1 + 1804920 * y 1 2 0 2 + 879775 * y 1 2 1 1 + 135350 * y 1 2 2 0 + 1459428 * y 2 0 1 2 + 493380 * y 2 0 2 1 + 652740 * y 2 1 0 2) ^ 2 +
    (1/259959139900304 : ℝ) * (79708629 * y 0 2 2 1 + 240128304 * y 1 0 2 2 - 58694166 * y 1 1 2 1 + 24912964 * y 1 2 0 2 - 19199650 * y 1 2 1 1 + 793615 * y 1 2 2 0 - 16078401 * y 2 0 1 2 - 8862360 * y 2 0 2 1 - 2050335 * y 2 1 0 2) ^ 2 +
    (3/1878310587746709820224560 : ℝ) * (1798534413845 * y 0 2 2 1 + 8242891451094 * y 1 1 2 1 + 3970119205636 * y 1 2 0 2 + 17337522898370 * y 1 2 1 1 + 4275113687535 * y 1 2 2 0 - 747980895305 * y 2 0 1 2 + 1794333637720 * y 2 0 2 1 + 1067826303433 * y 2 1 0 2 + 8374674708920 * y 2 1 1 1 + 1615503186544 * y 2 2 0 1) ^ 2 +
    (1/110582712029922262218131952040 : ℝ) * (-243712675082575 * y 0 2 2 1 - 784623165945080 * y 1 1 2 1 - 288697626009060 * y 1 2 0 2 - 2772802666399677 * y 1 2 2 0 + 1009580778011655 * y 2 0 1 2 + 1895880498656040 * y 2 0 2 1 + 1621806167096361 * y 2 1 0 2 + 6378230193444692 * y 2 1 1 1 + 3175590637255408 * y 2 2 0 1) ^ 2 +
    (1/131813734681936505039595598293020 : ℝ) * (117358304028648455 * y 0 2 2 1 + 181862496338436628 * y 1 1 2 1 - 41931409556354988 * y 1 2 0 2 - 36682525945425315 * y 1 2 2 0 - 1791450394613775 * y 2 0 1 2 + 69850280948636480 * y 2 0 2 1 - 22641892730386929 * y 2 1 0 2 + 8163566164273728 * y 2 2 0 1) ^ 2 +
    (3/671089282536982413831804979330 : ℝ) * (2904650468117 * y 0 2 2 1 + 259422339402799 * y 1 2 0 2 + 3259463744473477 * y 1 2 2 0 - 267719419531612 * y 2 0 1 2 + 534745880701319 * y 2 0 2 1 - 543042960830132 * y 2 1 0 2 + 6907851603286920 * y 2 2 0 1) ^ 2 +
    (1/26001430283501078956762757338365 : ℝ) * (-5996142462373367 * y 0 2 2 1 + 12384345763853296 * y 1 2 0 2 + 5293116958374513 * y 1 2 2 0 + 73912059701664957 * y 2 0 1 2 + 38215502798542016 * y 2 0 2 1 + 48080902666976237 * y 2 1 0 2) ^ 2 +
    (2/2298897038819950591731317145449061 : ℝ) * (80484516617474369 * y 0 2 2 1 + 264023990540569862 * y 1 2 0 2 - 82635424271348085 * y 1 2 2 0 - 109213672936666214 * y 2 0 2 1 + 373237663477236076 * y 2 1 0 2) ^ 2 +
    (1/483085483964757375697804847206222314 : ℝ) * (5376367328128187337 * y 0 2 2 1 + 1226314981305381307 * y 1 2 0 2 + 2078333625346653257 * y 1 2 2 0 + 1226314981305381307 * y 2 0 2 1) ^ 2 +
    (31262560/16137161172350782126210331577 : ℝ) * (26662678177 * y 1 2 0 2 + 162080946134 * y 1 2 2 0 + 26662678177 * y 2 0 2 1) ^ 2 +
    (288891420480/81040473067 : ℝ) * (y 1 2 0 2 + y 2 0 2 1) ^ 2 +
    (1/714 : ℝ) * (714 * y 0 0 2 2 + 216 * y 0 1 1 2 + 30 * y 0 1 2 1 + 88 * y 0 2 0 2 + 10 * y 0 2 1 1 + 5 * y 0 2 2 0 + 30 * y 1 0 1 2 + 10 * y 1 1 0 2 + 5 * y 2 0 0 2) ^ 2 +
    (1/714 : ℝ) * (5 * y 0 2 2 0 + 10 * y 1 1 2 0 + 30 * y 1 2 1 0 + 5 * y 2 0 0 2 + 10 * y 2 0 1 1 + 88 * y 2 0 2 0 + 30 * y 2 1 0 1 + 216 * y 2 1 1 0 + 714 * y 2 2 0 0) ^ 2 +
    (1/6296766 : ℝ) * (52914 * y 0 1 1 2 + 28551 * y 0 1 2 1 + 10636 * y 0 2 0 2 + 7375 * y 0 2 1 1 + 1010 * y 0 2 2 0 + 28551 * y 1 0 1 2 + 10710 * y 1 0 2 1 + 7375 * y 1 1 0 2 + 1010 * y 2 0 0 2) ^ 2 +
    (1/6296766 : ℝ) * (1010 * y 0 2 2 0 + 7375 * y 1 1 2 0 + 10710 * y 1 2 0 1 + 28551 * y 1 2 1 0 + 1010 * y 2 0 0 2 + 7375 * y 2 0 1 1 + 10636 * y 2 0 2 0 + 28551 * y 2 1 0 1 + 52914 * y 2 1 1 0) ^ 2 +
    (1/10414304186 : ℝ) * (1771341 * y 0 1 2 1 + 47484 * y 0 2 0 2 + 1088499 * y 0 2 1 1 + 148220 * y 0 2 2 0 - 239391 * y 1 0 1 2 + 913874 * y 1 0 2 1 - 199075 * y 1 1 0 2 + 352760 * y 1 1 1 1 + 88190 * y 1 2 0 1 - 28160 * y 2 0 0 2 + 88190 * y 2 0 1 1) ^ 2 +
    (1/10414304186 : ℝ) * (148220 * y 0 2 2 0 + 88190 * y 1 0 2 1 + 88190 * y 1 1 0 2 + 352760 * y 1 1 1 1 + 1088499 * y 1 1 2 0 + 913874 * y 1 2 0 1 + 1771341 * y 1 2 1 0 - 28160 * y 2 0 0 2 - 199075 * y 2 0 1 1 + 47484 * y 2 0 2 0 - 239391 * y 2 1 0 1) ^ 2 +
    (1/11457446900900 : ℝ) * (1804392 * y 0 2 0 2 - 1739669 * y 0 2 1 1 - 272110 * y 0 2 2 0 + 58214100 * y 1 0 1 2 + 34727212 * y 1 0 2 1 + 35537781 * y 1 1 0 2 + 13404880 * y 1 1 1 1 + 2952235 * y 1 1 2 0 + 3351220 * y 1 2 0 1 + 4834390 * y 2 0 0 2 + 398985 * y 2 0 1 1) ^ 2 +
    (1/11457446900900 : ℝ) * (2952235 * y 0 2 1 1 - 272110 * y 0 2 2 0 + 3351220 * y 1 0 2 1 + 398985 * y 1 1 0 2 + 13404880 * y 1 1 1 1 - 1739669 * y 1 1 2 0 + 34727212 * y 1 2 0 1 + 4834390 * y 2 0 0 2 + 35537781 * y 2 0 1 1 + 1804392 * y 2 0 2 0 + 58214100 * y 2 1 0 1) ^ 2 +
    (1/417700976350 : ℝ) * (926332 * y 0 2 0 2 + 3771431 * y 0 2 1 1 + 781180 * y 0 2 2 0 + 2489592 * y 1 0 2 1 + 3771431 * y 1 1 0 2 + 16359580 * y 1 1 1 1 + 3771431 * y 1 1 2 0 + 2489592 * y 1 2 0 1 + 781180 * y 2 0 0 2 + 3771431 * y 2 0 1 1 + 926332 * y 2 0 2 0) ^ 2 +
    (1/1617802057401922175 : ℝ) * (4531337911 * y 0 2 0 2 + 9498298733 * y 0 2 1 1 + 20818988435 * y 0 2 2 0 - 1533277314 * y 1 0 2 1 + 1097654403 * y 1 1 0 2 + 9498298733 * y 1 1 2 0 - 1533277314 * y 1 2 0 1 + 713064615 * y 2 0 0 2 + 1097654403 * y 2 0 1 1 + 4531337911 * y 2 0 2 0) ^ 2 +
    (1/28996350918693195259250 : ℝ) * (586212030802 * y 0 2 0 2 + 103458798051 * y 0 2 1 1 - 198357665148 * y 1 0 2 1 + 1267322928701 * y 1 1 0 2 + 103458798051 * y 1 1 2 0 - 198357665148 * y 1 2 0 1 + 2785567705100 * y 2 0 0 2 + 1267322928701 * y 2 0 1 1 + 586212030802 * y 2 0 2 0) ^ 2 +
    (1/4481017872474676688137977373135684250 : ℝ) * (7830313408874526344 * y 0 2 0 2 + 23212079847607641547 * y 0 2 1 1 - 9926680192590762406 * y 1 0 2 1 + 2375227162732173547 * y 1 1 0 2 - 9515380743073919193 * y 1 1 2 0 - 2012645012033187886 * y 1 2 0 1 + 4761964526291988807 * y 2 0 1 1 - 3383030614407559136 * y 2 0 2 0) ^ 2 +
    (288/222595125230231092026430937153168690177 : ℝ) * (2934648957122410916 * y 0 2 0 2 - 3720326397390178459 * y 1 0 2 1 + 9589624311635000291 * y 1 1 0 2 + 2394646149336979946 * y 1 1 2 0 - 754300150863279679 * y 1 2 0 1 - 4176133966611060875 * y 2 0 1 1 - 1267893984068680304 * y 2 0 2 0) ^ 2 +
    (4/1330784197431694884734244268703251081960925 : ℝ) * (-598701458663912604125 * y 0 2 0 2 - 1197402917327825208250 * y 1 0 2 1 + 5550933609847747760407 * y 1 1 2 0 - 3198014460355556121436 * y 1 2 0 1 + 2118984418961520152407 * y 2 0 1 1 + 2235951784226855895689 * y 2 0 2 0) ^ 2 +
    (501120/1216225954719035346493539488767048958383 : ℝ) * (-34205648098263875 * y 0 2 0 2 - 68411296196527750 * y 1 0 2 1 - 182712361329803812 * y 1 2 0 1 + 438205909204665938 * y 2 0 1 1 + 127746773937431063 * y 2 0 2 0) ^ 2 +
    (45/1819112953360781495320373030710723 : ℝ) * (8302548711232267 * y 0 2 0 2 + 16605097422464534 * y 1 0 2 1 - 464218764248222 * y 1 2 0 1 - 232109382124111 * y 2 0 2 0) ^ 2 +
    (14146453756389240/8302548711232267 : ℝ) * (2 * y 1 2 0 1 + y 2 0 2 0) ^ 2 +
    (1/74 : ℝ) * (222 * y 0 0 1 2 + 98 * y 0 0 2 1 + 83 * y 0 1 0 2 + 20 * y 0 1 1 1 + 5 * y 0 1 2 0 + 5 * y 0 2 0 1 + 15 * y 1 0 0 2) ^ 2 +
    (1/74 : ℝ) * (5 * y 0 2 1 0 + 5 * y 1 0 2 0 + 20 * y 1 1 1 0 + 98 * y 1 2 0 0 + 15 * y 2 0 0 1 + 83 * y 2 0 1 0 + 222 * y 2 1 0 0) ^ 2 +
    (1/1001590 : ℝ) * (-3324 * y 0 0 2 1 + 13535 * y 0 1 0 2 + 10624 * y 0 1 1 1 + 5357 * y 0 1 2 0 + 1065 * y 0 2 0 1 + 1110 * y 0 2 1 0 + 14961 * y 1 0 0 2 + 4440 * y 1 0 1 1 + 2220 * y 1 0 2 0) ^ 2 +
    (1/1001590 : ℝ) * (1110 * y 0 1 2 0 + 2220 * y 0 2 0 1 + 5357 * y 0 2 1 0 + 1065 * y 1 0 2 0 + 4440 * y 1 1 0 1 + 10624 * y 1 1 1 0 - 3324 * y 1 2 0 0 + 14961 * y 2 0 0 1 + 13535 * y 2 0 1 0) ^ 2 +
    (1/87916673710 : ℝ) * (2771584 * y 0 0 2 1 + 6495506 * y 0 1 1 1 + 1459428 * y 0 1 2 0 + 1804920 * y 0 2 0 1 + 652740 * y 0 2 1 0 - 1390686 * y 1 0 0 2 + 3138825 * y 1 0 1 1 + 493380 * y 1 0 2 0 + 879775 * y 1 1 0 1 + 135350 * y 2 0 0 1) ^ 2 +
    (1/259959139900304 : ℝ) * (240128304 * y 0 0 2 1 - 16078401 * y 0 1 2 0 + 24912964 * y 0 2 0 1 - 2050335 * y 0 2 1 0 + 79708629 * y 1 0 0 2 - 58694166 * y 1 0 1 1 - 8862360 * y 1 0 2 0 - 19199650 * y 1 1 0 1 + 793615 * y 2 0 0 1) ^ 2 +
    (3/1878310587746709820224560 : ℝ) * (-747980895305 * y 0 1 2 0 + 3970119205636 * y 0 2 0 1 + 1067826303433 * y 0 2 1 0 + 1798534413845 * y 1 0 0 2 + 8242891451094 * y 1 0 1 1 + 1794333637720 * y 1 0 2 0 + 17337522898370 * y 1 1 0 1 + 8374674708920 * y 1 1 1 0 + 1615503186544 * y 1 2 0 0 + 4275113687535 * y 2 0 0 1) ^ 2 +
    (1/110582712029922262218131952040 : ℝ) * (1009580778011655 * y 0 1 2 0 - 288697626009060 * y 0 2 0 1 + 1621806167096361 * y 0 2 1 0 - 243712675082575 * y 1 0 0 2 - 784623165945080 * y 1 0 1 1 + 1895880498656040 * y 1 0 2 0 + 6378230193444692 * y 1 1 1 0 + 3175590637255408 * y 1 2 0 0 - 2772802666399677 * y 2 0 0 1) ^ 2 +
    (1/131813734681936505039595598293020 : ℝ) * (-1791450394613775 * y 0 1 2 0 - 41931409556354988 * y 0 2 0 1 - 22641892730386929 * y 0 2 1 0 + 117358304028648455 * y 1 0 0 2 + 181862496338436628 * y 1 0 1 1 + 69850280948636480 * y 1 0 2 0 + 8163566164273728 * y 1 2 0 0 - 36682525945425315 * y 2 0 0 1) ^ 2 +
    (3/671089282536982413831804979330 : ℝ) * (-267719419531612 * y 0 1 2 0 + 259422339402799 * y 0 2 0 1 - 543042960830132 * y 0 2 1 0 + 2904650468117 * y 1 0 0 2 + 534745880701319 * y 1 0 2 0 + 6907851603286920 * y 1 2 0 0 + 3259463744473477 * y 2 0 0 1) ^ 2 +
    (1/26001430283501078956762757338365 : ℝ) * (73912059701664957 * y 0 1 2 0 + 12384345763853296 * y 0 2 0 1 + 48080902666976237 * y 0 2 1 0 - 5996142462373367 * y 1 0 0 2 + 38215502798542016 * y 1 0 2 0 + 5293116958374513 * y 2 0 0 1) ^ 2 +
    (2/2298897038819950591731317145449061 : ℝ) * (264023990540569862 * y 0 2 0 1 + 373237663477236076 * y 0 2 1 0 + 80484516617474369 * y 1 0 0 2 - 109213672936666214 * y 1 0 2 0 - 82635424271348085 * y 2 0 0 1) ^ 2 +
    (1/483085483964757375697804847206222314 : ℝ) * (1226314981305381307 * y 0 2 0 1 + 5376367328128187337 * y 1 0 0 2 + 1226314981305381307 * y 1 0 2 0 + 2078333625346653257 * y 2 0 0 1) ^ 2 +
    (31262560/16137161172350782126210331577 : ℝ) * (26662678177 * y 0 2 0 1 + 26662678177 * y 1 0 2 0 + 162080946134 * y 2 0 0 1) ^ 2 +
    (288891420480/81040473067 : ℝ) * (y 0 2 0 1 + y 1 0 2 0) ^ 2 +
    (1/714 : ℝ) * (714 * y 0 0 0 2 + 246 * y 0 0 1 1 + 113 * y 0 0 2 0 + 30 * y 0 1 0 1 + 10 * y 0 1 1 0 + 5 * y 0 2 0 0) ^ 2 +
    (1/714 : ℝ) * (5 * y 0 0 2 0 + 10 * y 0 1 1 0 + 113 * y 0 2 0 0 + 30 * y 1 0 1 0 + 246 * y 1 1 0 0 + 714 * y 2 0 0 0) ^ 2 +
    (1/9760380 : ℝ) * (82020 * y 0 0 1 1 + 18691 * y 0 0 2 0 + 33756 * y 0 1 0 1 + 7325 * y 0 1 1 0 + 985 * y 0 2 0 0 + 5355 * y 1 0 0 1) ^ 2 +
    (1/9760380 : ℝ) * (985 * y 0 0 2 0 + 7325 * y 0 1 1 0 + 18691 * y 0 2 0 0 + 5355 * y 1 0 0 1 + 33756 * y 1 0 1 0 + 82020 * y 1 1 0 0) ^ 2 +
    (1/548251754 : ℝ) * (-9838 * y 0 0 2 0 + 237384 * y 0 1 0 1 + 74695 * y 0 1 1 0 - 9838 * y 0 2 0 0 + 601593 * y 1 0 0 1 + 237384 * y 1 0 1 0) ^ 2 +
    (1/4911463405990 : ℝ) * (15132188 * y 0 0 2 0 + 19141167 * y 0 1 0 1 + 48984580 * y 0 1 1 0 + 15132188 * y 0 2 0 0 + 19141167 * y 1 0 1 0) ^ 2 +
    (27/7198737469924012063490 : ℝ) * (215009885543 * y 0 0 2 0 - 79491638144 * y 0 1 0 1 + 44450476441 * y 0 2 0 0 - 35131202496 * y 1 0 1 0) ^ 2 +
    (36/9250943136128602088315 : ℝ) * (-18761197537 * y 0 1 0 1 + 206523188184 * y 0 2 0 0 - 72475376353 * y 1 0 1 0) ^ 2 +
    (9/91774094259994704147970 : ℝ) * (1066504096517 * y 0 1 0 1 - 986212666363 * y 1 0 1 0) ^ 2 +
    (17237852206848/1066504096517 : ℝ) * (y 1 0 1 0) ^ 2 +
    (9/110 : ℝ) * (110 * y 0 0 0 1 + 41 * y 0 0 1 0 + 5 * y 0 1 0 0) ^ 2 +
    (9/110 : ℝ) * (5 * y 0 0 1 0 + 41 * y 0 1 0 0 + 110 * y 1 0 0 0) ^ 2 +
    (9/176935 : ℝ) * (3217 * y 0 0 1 0 + 1775 * y 0 1 0 0) ^ 2 +
    (64786176/176935 : ℝ) * (y 0 1 0 0) ^ 2 +
    (1404 : ℝ) * (y 0 0 0 0) ^ 2 := by
  simp only [Fin.sum_univ_three, G4_0000, G4_0001, G4_0002, G4_0010, G4_0011, G4_0012, G4_0020, G4_0021, G4_0022, G4_0100, G4_0101, G4_0102, G4_0110, G4_0111, G4_0112, G4_0120, G4_0121, G4_0122, G4_0200, G4_0201, G4_0202, G4_0210, G4_0211, G4_0212, G4_0220, G4_0221, G4_0222, G4_1000, G4_1001, G4_1002, G4_1010, G4_1011, G4_1012, G4_1020, G4_1021, G4_1022, G4_1100, G4_1101, G4_1102, G4_1110, G4_1111, G4_1112, G4_1120, G4_1121, G4_1122, G4_1200, G4_1201, G4_1202, G4_1210, G4_1211, G4_1212, G4_1220, G4_1221, G4_1222, G4_2000, G4_2001, G4_2002, G4_2010, G4_2011, G4_2012, G4_2020, G4_2021, G4_2022, G4_2100, G4_2101, G4_2102, G4_2110, G4_2111, G4_2112, G4_2120, G4_2121, G4_2122, G4_2200, G4_2201, G4_2202, G4_2210, G4_2211, G4_2212, G4_2220, G4_2221, G4_2222]
  ring

set_option maxHeartbeats 0 in
/-- `h₄² ≥ (2/5) h₄` on four sites, polynomial form. -/
theorem quad4_nonneg (y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
    12 * (∑ a, ∑ b, ∑ c, ∑ d, y a b c d * G4 y a b c d) ≤ 5 * (∑ a, ∑ b, ∑ c, ∑ d, G4 y a b c d ^ 2) := by
  have h := sos4 y
  have : 0 ≤ 5 * (∑ a, ∑ b, ∑ c, ∑ d, G4 y a b c d ^ 2) -
      12 * (∑ a, ∑ b, ∑ c, ∑ d, y a b c d * G4 y a b c d) := by
    rw [h]; positivity
  linarith

/-! ## Four sites inside a chain of arbitrary length -/

section Slice

variable {L : ℕ} {s0 s1 s2 s3 : Fin L}

/-- Four pairwise distinct sites. -/
structure Distinct4 (s0 s1 s2 s3 : Fin L) : Prop where
  h01 : s0 ≠ s1
  h02 : s0 ≠ s2
  h03 : s0 ≠ s3
  h12 : s1 ≠ s2
  h13 : s1 ≠ s3
  h23 : s2 ≠ s3

/-- Overwrite the four sites `s0, s1, s2, s3` of `σ` by `a, b, c, d`. -/
def put (s0 s1 s2 s3 : Fin L) (σ : Cfg L) (a b c d : Fin 3) : Cfg L :=
  fun j => if j = s3 then d else if j = s2 then c else if j = s1 then b else if j = s0 then a else σ j

variable (hd : Distinct4 s0 s1 s2 s3) (σ : Cfg L) (a b c d : Fin 3)
include hd

lemma put_s0 : put s0 s1 s2 s3 σ a b c d s0 = a := by
  simp [put, hd.h01, hd.h02, hd.h03]
lemma put_s1 : put s0 s1 s2 s3 σ a b c d s1 = b := by
  simp [put, hd.h12, hd.h13]
lemma put_s2 : put s0 s1 s2 s3 σ a b c d s2 = c := by
  simp [put, hd.h23]
omit hd in
lemma put_s3 : put s0 s1 s2 s3 σ a b c d s3 = d := by
  simp [put]
omit hd in
lemma put_put (a' b' c' d' : Fin 3) :
    put s0 s1 s2 s3 (put s0 s1 s2 s3 σ a b c d) a' b' c' d' = put s0 s1 s2 s3 σ a' b' c' d' := by
  funext j; simp only [put]; split_ifs <;> rfl
omit hd in
lemma put_self : put s0 s1 s2 s3 σ (σ s0) (σ s1) (σ s2) (σ s3) = σ := by
  funext j; simp only [put]; split_ifs <;> subst_vars <;> rfl

lemma upd2_put01 (p q : Fin 3) :
    upd2 (put s0 s1 s2 s3 σ a b c d) s0 s1 (p, q) = put s0 s1 s2 s3 σ p q c d := by
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hd
  funext j; simp only [upd2, put, Function.update_apply]
  split_ifs <;> subst_vars <;> simp_all
lemma upd2_put12 (p q : Fin 3) :
    upd2 (put s0 s1 s2 s3 σ a b c d) s1 s2 (p, q) = put s0 s1 s2 s3 σ a p q d := by
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hd
  funext j; simp only [upd2, put, Function.update_apply]
  split_ifs <;> subst_vars <;> simp_all
lemma upd2_put23 (p q : Fin 3) :
    upd2 (put s0 s1 s2 s3 σ a b c d) s2 s3 (p, q) = put s0 s1 s2 s3 σ a b p q := by
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hd
  funext j; simp only [upd2, put, Function.update_apply]
  split_ifs <;> subst_vars <;> simp_all

/-- `6 h` evaluated on a configuration with the four sites overwritten is `G4` of the slice. -/
lemma h_put (ψ : St L) :
    (bond s0 s1 ψ + bond s1 s2 ψ + bond s2 s3 ψ) (put s0 s1 s2 s3 σ a b c d) =
      G4 (fun a b c d => ψ (put s0 s1 s2 s3 σ a b c d)) a b c d / 6 := by
  simp only [Pi.add_apply, bond, put_s0 hd, put_s1 hd, put_s2 hd, put_s3, Fintype.sum_prod_type,
    upd2_put01 hd, upd2_put12 hd, upd2_put23 hd, P_eq, G4]
  simp only [Finset.sum_div, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring

omit σ a b c d in
/-- The involution `(σ, w) ↦ (σ[s ↦ w], σ|_s)`. -/
def swap4 : Equiv (Cfg L × (Fin 3 × Fin 3 × Fin 3 × Fin 3)) (Cfg L × (Fin 3 × Fin 3 × Fin 3 × Fin 3)) where
  toFun x := (put s0 s1 s2 s3 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2, (x.1 s0, x.1 s1, x.1 s2, x.1 s3))
  invFun x := (put s0 s1 s2 s3 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2, (x.1 s0, x.1 s1, x.1 s2, x.1 s3))
  left_inv x := by
    obtain ⟨σ, a, b, c, d⟩ := x
    simp only [put_s0 hd, put_s1 hd, put_s2 hd, put_s3, put_put, put_self]
  right_inv x := by
    obtain ⟨σ, a, b, c, d⟩ := x
    simp only [put_s0 hd, put_s1 hd, put_s2 hd, put_s3, put_put, put_self]

omit σ a b c d in
/-- **Local gap** of a block of three consecutive bonds on four distinct sites of a chain of any
length: `(2/5)·⟨ψ, hψ⟩ ≤ ⟨hψ, hψ⟩`, `h = P₂(s₀,s₁) + P₂(s₁,s₂) + P₂(s₂,s₃)`. -/
theorem local_gap (ψ : St L) :
    (2 / 5 : ℝ) * inner ψ (bond s0 s1 ψ + bond s1 s2 ψ + bond s2 s3 ψ) ≤
      inner (bond s0 s1 ψ + bond s1 s2 ψ + bond s2 s3 ψ)
        (bond s0 s1 ψ + bond s1 s2 ψ + bond s2 s3 ψ) := by
  set h := bond s0 s1 ψ + bond s1 s2 ψ + bond s2 s3 ψ with hh
  set F : Cfg L → ℝ := fun σ => h σ * h σ - 2 / 5 * (ψ σ * h σ) with hF
  have key : (81 : ℝ) * ∑ σ, F σ = ∑ σ, ∑ a, ∑ b, ∑ c, ∑ d, F (put s0 s1 s2 s3 σ a b c d) := by
    have e := (swap4 hd).sum_comp (fun x => F x.1)
    simp only [swap4, Equiv.coe_fn_mk, Fintype.sum_prod_type] at e
    rw [e]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.mul_sum, nsmul_eq_mul]
    exact Finset.sum_congr rfl fun σ _ => by push_cast; ring
  have slice : ∀ σ, 0 ≤ ∑ a, ∑ b, ∑ c, ∑ d, F (put s0 s1 s2 s3 σ a b c d) := by
    intro σ
    set y : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ := fun a b c d => ψ (put s0 s1 s2 s3 σ a b c d)
      with hy
    have hq := quad4_nonneg y
    have e : ∑ a, ∑ b, ∑ c, ∑ d, F (put s0 s1 s2 s3 σ a b c d) =
        (5 * (∑ a, ∑ b, ∑ c, ∑ d, G4 y a b c d ^ 2) -
          12 * (∑ a, ∑ b, ∑ c, ∑ d, y a b c d * G4 y a b c d)) / 180 := by
      simp only [hF, hh, h_put hd, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
      simp only [hy]; ring
    rw [e]; linarith
  have hF0 : 0 ≤ ∑ σ, F σ := by
    have := Finset.sum_nonneg fun σ (_ : σ ∈ (Finset.univ : Finset (Cfg L))) => slice σ
    rw [← key] at this; linarith
  have : inner h h - 2 / 5 * inner ψ h = ∑ σ, F σ := by
    simp only [inner, hF, Finset.mul_sum, ← Finset.sum_sub_distrib]
  linarith

end Slice

/-- The 4-site open AKLT chain: `(H₄)² ≥ (2/5)·H₄`, i.e. its gap is `≥ 2/5`. -/
theorem open4_gap (ψ : St 4) : (2 / 5 : ℝ) * inner ψ (H 4 ψ) ≤ inner (H 4 ψ) (H 4 ψ) := by
  have hd : Distinct4 (0 : Fin 4) 1 2 3 := ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩
  have e : H 4 ψ = bond 0 1 ψ + bond 1 2 ψ + bond 2 3 ψ := by
    rw [H_apply]; exact Fin.sum_univ_three _
  rw [e]; exact local_gap hd ψ

end APEX.AKLT.Gap

