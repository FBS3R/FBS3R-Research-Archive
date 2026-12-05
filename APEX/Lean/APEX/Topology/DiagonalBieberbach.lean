import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Flat 3-manifolds with diagonal holonomy: a freeness criterion and Hantzsche–Wendt (APEX-TOP-4)

**Status: KNOWN_RESULT (Hantzsche–Wendt 1935; Wolf §3.5), formalized as a uniform criterion.**

A *type table* `T` is a finite set of pairs `(ε, p)`, `ε ∈ {±1}³` (diagonal linear part),
`p ∈ {0,1}³` (half-translation pattern). It defines the set `Γ_T` of affine maps of `ℝ³`

  `g_{ε,s}(x) = (ε_i x_i + s_i / 2)_i`,  `s ∈ ℤ³`, `(ε, s mod 2) ∈ T`.

## Main results
* `act_comp`, `mem_comp`: if `T` is closed under `(ε,p)(ε',p') = (εε', p+p' mod 2)`, `Γ_T` is closed
  under composition; `act_inv`, `mem_inv`: and under inverses — `Γ_T` is a group.
* `act_free`: **freeness criterion.** If every non-identity type `(ε, p) ≠ (1, 0)` has a coordinate
  `i` with `ε_i = 1` and `p_i = 1`, then no non-identity element of `Γ_T` has a fixed point
  (so `ℝ³/Γ_T` is a manifold).
* Instances (all hypotheses checked by `decide`): `E1` (3-torus), `E2` (half-turn space),
  `E6` (**Hantzsche–Wendt**, holonomy `ℤ₂ × ℤ₂`, the only orientable flat 3-manifold with
  non-cyclic holonomy), `G1` (non-orientable glide space `x ↦ (x₁+½, −x₂, x₃)`).
* `hw_orientable`, `hw_holonomy_not_cyclic`: every HW type has `det ε = 1`, and all three
  non-identity types square to the identity, so the holonomy is the Klein four-group.
* `G1_nonorientable`: the glide type has `det ε = −1`.

Not formalized: compactness of the quotient for E6/G1, homology, the full classification.
-/

namespace APEX.Topology.DiagonalBieberbach

abbrev V := Fin 3 → ℤ
abbrev Ty := V × V

/-- The affine map `x ↦ ε x + s/2`. -/
noncomputable def act (ε s : V) (x : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => ε i * x i + (s i : ℝ) / 2

/-- Membership in `Γ_T`. -/
def Mem (T : Finset Ty) (ε s : V) : Prop := (ε, fun i => s i % 2) ∈ T

def Closed (T : Finset Ty) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, (a.1 * b.1, fun i => (a.2 i + b.2 i) % 2) ∈ T

def Signs (T : Finset Ty) : Prop := ∀ a ∈ T, ∀ i, a.1 i = 1 ∨ a.1 i = -1

def Patterns (T : Finset Ty) : Prop := ∀ a ∈ T, ∀ i, a.2 i = 0 ∨ a.2 i = 1

/-- Freeness criterion: every non-identity type moves some fixed axis by a half period. -/
def FreeCrit (T : Finset Ty) : Prop :=
  ∀ a ∈ T, a ≠ (1, 0) → ∃ i, a.1 i = 1 ∧ a.2 i = 1

instance (T : Finset Ty) : Decidable (Closed T) := by unfold Closed; infer_instance
instance (T : Finset Ty) : Decidable (Signs T) := by unfold Signs; infer_instance
instance (T : Finset Ty) : Decidable (Patterns T) := by unfold Patterns; infer_instance
instance (T : Finset Ty) : Decidable (FreeCrit T) := by unfold FreeCrit; infer_instance

theorem act_comp (ε s ε' s' : V) (x : Fin 3 → ℝ) :
    act ε s (act ε' s' x) = act (ε * ε') (ε * s' + s) x := by
  funext i; simp only [act, Pi.mul_apply, Pi.add_apply]; push_cast; ring

theorem mem_comp {T : Finset Ty} (hC : Closed T) (hS : Signs T) {ε s ε' s' : V}
    (h : Mem T ε s) (h' : Mem T ε' s') : Mem T (ε * ε') (ε * s' + s) := by
  have := hC _ h _ h'
  unfold Mem
  convert this using 2
  funext i
  simp only [Pi.mul_apply, Pi.add_apply]
  rcases hS _ h i with he | he <;> simp only at he <;> rw [he] <;> omega

theorem act_inv {T : Finset Ty} (hS : Signs T) {ε s : V} (h : Mem T ε s) (x : Fin 3 → ℝ) :
    act ε (-(ε * s)) (act ε s x) = x := by
  funext i
  simp only [act, Pi.neg_apply, Pi.mul_apply]
  rcases hS _ h i with he | he <;> simp only at he <;> rw [he] <;> push_cast <;> ring

theorem mem_inv {T : Finset Ty} (hS : Signs T) {ε s : V} (h : Mem T ε s) :
    Mem T ε (-(ε * s)) := by
  have hS' := hS _ h
  unfold Mem at h ⊢
  convert h using 3 with i
  simp only [Pi.neg_apply, Pi.mul_apply]
  rcases hS' i with he | he <;> simp only at he <;> rw [he] <;> omega

/-- **Freeness.** Under `FreeCrit`, an element of `Γ_T` with a fixed point is the identity. -/
theorem act_free {T : Finset Ty} (hF : FreeCrit T) {ε s : V}
    (h : Mem T ε s) (x : Fin 3 → ℝ) (hx : act ε s x = x) : ε = 1 ∧ s = 0 := by
  by_cases hid : (ε, fun i => s i % 2) = ((1 : V), (0 : V))
  · have hε : ε = 1 := (Prod.mk.inj hid).1
    subst hε
    refine ⟨rfl, ?_⟩
    funext i
    have := congrFun hx i
    simp only [act, Pi.one_apply, Int.cast_one, one_mul] at this
    have : (s i : ℝ) = 0 := by linarith
    exact_mod_cast this
  · obtain ⟨i, hi1, hi2⟩ := hF _ h hid
    simp only at hi1 hi2
    have := congrFun hx i
    simp only [act, hi1, Int.cast_one, one_mul] at this
    have : (s i : ℝ) = 0 := by linarith
    have hs : s i = 0 := by exact_mod_cast this
    rw [hs] at hi2
    simp at hi2

/-! ## Instances -/

/-- Hantzsche–Wendt `E6`: identity, and the three screw types
`a = (+,−,−; ½,½,0)`, `b = (−,+,−; 0,½,½)`, `c = (−,−,+; ½,0,½)`. -/
def HW : Finset Ty :=
  {(![1, 1, 1], ![0, 0, 0]), (![1, -1, -1], ![1, 1, 0]), (![-1, 1, -1], ![0, 1, 1]),
   (![-1, -1, 1], ![1, 0, 1])}

/-- The 3-torus. -/
def E1 : Finset Ty := {(![1, 1, 1], ![0, 0, 0])}

/-- Half-turn space: rotation by `π` about the `z`-axis with half translation along `z`. -/
def E2 : Finset Ty := {(![1, 1, 1], ![0, 0, 0]), (![-1, -1, 1], ![0, 0, 1])}

/-- Non-orientable glide space (first amphicosm): `x ↦ (x₁ + ½, −x₂, x₃)`. -/
def G1 : Finset Ty := {(![1, 1, 1], ![0, 0, 0]), (![1, -1, 1], ![1, 0, 0])}

theorem one_eq : ((1 : V), (0 : V)) = (![1, 1, 1], ![0, 0, 0]) := by
  ext i <;> fin_cases i <;> rfl

theorem HW_valid : Closed HW ∧ Signs HW ∧ Patterns HW ∧ FreeCrit HW := by
  unfold FreeCrit; rw [one_eq]; refine ⟨by decide, by decide, by decide, by decide⟩

theorem E1_valid : Closed E1 ∧ Signs E1 ∧ Patterns E1 ∧ FreeCrit E1 := by
  unfold FreeCrit; rw [one_eq]; refine ⟨by decide, by decide, by decide, by decide⟩

theorem E2_valid : Closed E2 ∧ Signs E2 ∧ Patterns E2 ∧ FreeCrit E2 := by
  unfold FreeCrit; rw [one_eq]; refine ⟨by decide, by decide, by decide, by decide⟩

theorem G1_valid : Closed G1 ∧ Signs G1 ∧ Patterns G1 ∧ FreeCrit G1 := by
  unfold FreeCrit; rw [one_eq]; refine ⟨by decide, by decide, by decide, by decide⟩

/-- Hantzsche–Wendt acts freely. -/
theorem hw_free {ε s : V} (h : Mem HW ε s) (x : Fin 3 → ℝ) (hx : act ε s x = x) :
    ε = 1 ∧ s = 0 :=
  act_free HW_valid.2.2.2 h x hx

/-- All HW types preserve orientation (`det ε = ε₀ ε₁ ε₂ = 1`). -/
theorem hw_orientable : ∀ a ∈ HW, a.1 0 * a.1 1 * a.1 2 = 1 := by decide

/-- Holonomy of HW is the Klein four-group: three distinct non-identity linear parts, each an
involution, so it is not cyclic. -/
theorem hw_holonomy_not_cyclic :
    (∀ a ∈ HW, a.1 * a.1 = 1) ∧ (HW.image Prod.fst).card = 4 := by
  refine ⟨?_, by decide⟩
  intro a ha
  have := HW_valid.2.1 a ha
  funext i
  rcases this i with h | h <;> simp [Pi.mul_apply, h]

/-- The glide space is non-orientable. -/
theorem G1_nonorientable : ∃ a ∈ G1, a.1 0 * a.1 1 * a.1 2 = -1 := by decide

end APEX.Topology.DiagonalBieberbach
