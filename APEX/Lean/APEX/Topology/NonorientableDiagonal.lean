import APEX.Topology.DiagonalBieberbach

/-!
# Non-orientable flat 3-manifolds with holonomy `ℤ₂ × ℤ₂` (APEX-TOP-6)

**Status: KNOWN_RESULT (Wolf §3.5; Conway–Rossetti, "Describing the platycosms", 2003), formalized
as instances of the diagonal freeness criterion of `DiagonalBieberbach` (APEX-TOP-4).**

Two type tables with linear parts `{1, diag(+,−,+), diag(−,−,+), diag(−,+,+)}`:

* `A1`: `a = (+,−,+; ½,0,0)` (glide), `b = (−,−,+; 0,0,½)` (half-turn screw), `ab = (−,+,+; ½,0,½)`;
* `A2`: same `a`, `b = (−,−,+; 0,½,½)`, `ab = (−,+,+; ½,½,½)`.

## Main results
* `A1_valid`, `A2_valid`: both tables are closed, and satisfy the freeness criterion, so the groups
  `Γ_{A1}`, `Γ_{A2}` act freely on `ℝ³` (`A1_free`, `A2_free`).
* `A1_nonorientable`, `A2_nonorientable`: both contain an orientation-reversing element.
* `A1_holonomy`, `A2_holonomy`: the holonomy is the Klein four-group (three distinct involutions).

Together with `E1, E2, E6 (HW), G1` (round 9) and the rotation spaces `E3, E4, E5` of
`FlatSpaceForms`, this gives explicit free actions with holonomy groups `1, ℤ₂, ℤ₃, ℤ₄, ℤ₆, ℤ₂²`
in both orientable and non-orientable versions where they exist.

Not proved here: that `A1` and `A2` are non-isomorphic (Wolf lists two such manifolds, the
"amphidicosms", distinguished by `H₁`), compactness of the quotients, and the completeness of the
list of ten (the Bieberbach classification in dimension 3 remains a literature result here).
-/

namespace APEX.Topology.NonorientableDiagonal

open APEX.Topology.DiagonalBieberbach

def A1 : Finset Ty :=
  {(![1, 1, 1], ![0, 0, 0]), (![1, -1, 1], ![1, 0, 0]), (![-1, -1, 1], ![0, 0, 1]),
   (![-1, 1, 1], ![1, 0, 1])}

def A2 : Finset Ty :=
  {(![1, 1, 1], ![0, 0, 0]), (![1, -1, 1], ![1, 0, 0]), (![-1, -1, 1], ![0, 1, 1]),
   (![-1, 1, 1], ![1, 1, 1])}

theorem A1_valid : Closed A1 ∧ Signs A1 ∧ Patterns A1 ∧ FreeCrit A1 := by
  unfold FreeCrit; rw [one_eq]; refine ⟨by decide, by decide, by decide, by decide⟩

theorem A2_valid : Closed A2 ∧ Signs A2 ∧ Patterns A2 ∧ FreeCrit A2 := by
  unfold FreeCrit; rw [one_eq]; refine ⟨by decide, by decide, by decide, by decide⟩

theorem A1_free {ε s : V} (h : Mem A1 ε s) (x : Fin 3 → ℝ) (hx : act ε s x = x) :
    ε = 1 ∧ s = 0 :=
  act_free A1_valid.2.2.2 h x hx

theorem A2_free {ε s : V} (h : Mem A2 ε s) (x : Fin 3 → ℝ) (hx : act ε s x = x) :
    ε = 1 ∧ s = 0 :=
  act_free A2_valid.2.2.2 h x hx

theorem A1_nonorientable : ∃ a ∈ A1, a.1 0 * a.1 1 * a.1 2 = -1 := by decide

theorem A2_nonorientable : ∃ a ∈ A2, a.1 0 * a.1 1 * a.1 2 = -1 := by decide

theorem A1_holonomy : (∀ a ∈ A1, a.1 * a.1 = 1) ∧ (A1.image Prod.fst).card = 4 := by
  refine ⟨?_, by decide⟩
  intro a ha
  have := A1_valid.2.1 a ha
  funext i
  rcases this i with h | h <;> simp [Pi.mul_apply, h]

theorem A2_holonomy : (∀ a ∈ A2, a.1 * a.1 = 1) ∧ (A2.image Prod.fst).card = 4 := by
  refine ⟨?_, by decide⟩
  intro a ha
  have := A2_valid.2.1 a ha
  funext i
  rcases this i with h | h <;> simp [Pi.mul_apply, h]

end APEX.Topology.NonorientableDiagonal
