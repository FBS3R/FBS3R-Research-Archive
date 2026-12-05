import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
# FBS3R-W053#1 (IRTC, Theorem 4): the finite-dimensional / linear-algebraic content

Audit claim `FBS3R-W053#1`: «Теорема о разделении локального переноса и фактор-проекции (IRTC).»
Statement: on `S³/Γ` with `Γ`-equivariant lifts, linear perturbation evolution is the cover
evolution restricted to `P_Γ V_β`; the quotient changes only initial data, multiplicities and sky
projection.

## Setting (general, as honest as possible)
`K` any field, `G` any finite group with `|G|` invertible in `K` (automatic in characteristic 0;
needed for the averaging projector to exist), `V` any `K`-module, `ρ : G →* End_K V` a linear action
(in the application: deck transformations acting on perturbation fields by pull-back, on each
eigenspace `V_β`). `P = |G|⁻¹ Σ_g ρ(g)`, `Inv ρ = {v | ∀ g, ρ g v = v}` (= fields on the cover that
descend to the quotient). `U : T → End_K V` is any family of `G`-equivariant evolution operators
(any index type `T`, e.g. time `ℝ`).

## Proved (no `sorry`)
* `proj_mul_rho`, `rho_mul_proj`, `proj_idem` (`P² = P`), `range_proj` (`range P = Inv ρ`),
  `proj_eq_self_iff`.
* `commute_proj` : `U` equivariant ⇒ `U P = P U` (no assumption on `|G|` needed).
* `mapsTo_inv`, `evolQ` (the quotient evolution := restriction of `U t` to `Inv ρ = P V`),
  `evolQ_apply` (it *is* `U t` on those vectors), `evolQ_mul`, `evolQ_one` (it inherits the
  semigroup law / identity from `U`), `proj_evol` (projecting a cover solution gives the quotient
  solution with projected initial data: `P (U t u₀) = U t (P u₀)`: only the initial data change),
  `trajectory_inv_iff` (if `U t₀ = 1`, a cover trajectory descends for all times iff its initial
  datum does).
* Multiplicities: for a `ρ`-stable subspace `W` (e.g. `V_β = ker (L − β)` with `L` equivariant,
  `eigen_stable`), `map_proj_eq` (`P W = W ⊓ Inv ρ`), `evol_mapsTo_eigen` (evolution commuting with
  `L` preserves `P V_β`), and the **multiplicity formula** `multiplicity_formula`:
  `dim (P_Γ W) = |G|⁻¹ Σ_g tr(ρ g|_W)` (in `K`; for `W = V_β` this is the quotient multiplicity),
  for finite-dimensional `W`.
* `irtc` bundles everything.
* Non-vacuous instance (`Example`): `G = ℤ/3` (as `Multiplicative (ZMod 3)`) acting on
  `V = (ZMod 3 → ℚ)` by translation, `U t = 1 + t Δ` with `Δ` the cyclic discrete Laplacian
  (equivariant), `Inv = constants` with `dim = 1`; `V_{-3} = ker(Δ + 3)` contains a nonzero mode
  but `P V_{-3} = 0` (the quotient kills it), while `P V_0` has dimension `1`; the trace formula
  then gives `Σ_g tr(ρ g) = 3`.

## Not formalised
The geometric part: Riemannian coverings `S³ → S³/Γ`, the identification of fields on the
quotient with `Γ`-invariant fields on the cover, linear PDE evolution on manifolds and the "sky
projection". Only the linear-algebraic skeleton (which is exactly what Theorem 4 uses once those
identifications are made) is proved.
-/

set_option linter.unusedSectionVars false

namespace APEX.Archive.W053c

open Module

variable {K V G T : Type*} [Field K] [AddCommGroup V] [Module K V] [Group G] [Fintype G]

/-- The averaging projector `P = |G|⁻¹ Σ_g ρ g`. -/
noncomputable def proj (ρ : G →* Module.End K V) : Module.End K V :=
  (Fintype.card G : K)⁻¹ • ∑ g, ρ g

/-- The invariant subspace (fields that descend to the quotient). -/
def inv (ρ : G →* Module.End K V) : Submodule K V where
  carrier := {v | ∀ g, ρ g v = v}
  add_mem' ha hb g := by simp [map_add, ha g, hb g]
  zero_mem' g := map_zero _
  smul_mem' c v hv g := by simp [hv g]

variable (ρ : G →* Module.End K V)

lemma sum_rho_mul (h : G) : (∑ g, ρ g) * ρ h = ∑ g, ρ g := by
  rw [Finset.sum_mul]
  simp_rw [← map_mul]
  exact Fintype.sum_equiv (Equiv.mulRight h) _ _ (fun _ => rfl)

lemma rho_mul_sum (h : G) : ρ h * (∑ g, ρ g) = ∑ g, ρ g := by
  rw [Finset.mul_sum]
  simp_rw [← map_mul]
  exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ (fun _ => rfl)

theorem proj_mul_rho (h : G) : proj ρ * ρ h = proj ρ := by
  rw [proj, smul_mul_assoc, sum_rho_mul]

theorem rho_mul_proj (h : G) : ρ h * proj ρ = proj ρ := by
  rw [proj, mul_smul_comm, rho_mul_sum]

variable {ρ}

theorem proj_idem (hG : (Fintype.card G : K) ≠ 0) : proj ρ * proj ρ = proj ρ := by
  nth_rewrite 2 [proj]
  rw [mul_smul_comm, Finset.mul_sum]
  simp_rw [proj_mul_rho]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul K, smul_smul,
    inv_mul_cancel₀ hG, one_smul]

theorem proj_mem (v : V) : proj ρ v ∈ inv ρ := fun g => by
  rw [← mul_apply_eq_comp, rho_mul_proj]

theorem proj_of_mem (hG : (Fintype.card G : K) ≠ 0) {v : V} (hv : v ∈ inv ρ) : proj ρ v = v := by
  simp only [proj, LinearMap.smul_apply, LinearMap.sum_apply]
  simp_rw [show ∀ g, ρ g v = v from hv]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul K, smul_smul,
    inv_mul_cancel₀ hG, one_smul]

theorem proj_eq_self_iff (hG : (Fintype.card G : K) ≠ 0) (v : V) : proj ρ v = v ↔ v ∈ inv ρ :=
  ⟨fun h => h ▸ proj_mem v, proj_of_mem hG⟩

/-- `P_Γ V = Inv ρ`. -/
theorem range_proj (hG : (Fintype.card G : K) ≠ 0) : LinearMap.range (proj ρ) = inv ρ := by
  ext v
  exact ⟨fun ⟨w, hw⟩ => hw ▸ proj_mem w, fun hv => ⟨v, proj_of_mem hG hv⟩⟩

/-- An equivariant operator commutes with the projector. -/
theorem commute_proj (U : Module.End K V) (hU : ∀ g, U * ρ g = ρ g * U) :
    U * proj ρ = proj ρ * U := by
  rw [proj, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  simp_rw [hU]

theorem mapsTo_inv (U : Module.End K V) (hU : ∀ g, U * ρ g = ρ g * U) {v : V} (hv : v ∈ inv ρ) :
    U v ∈ inv ρ := fun g => by
  rw [← mul_apply_eq_comp, ← hU g, mul_apply_eq_comp, hv g]

/-- The evolution on the quotient: the restriction of `U t` to `Inv ρ = P_Γ V`. -/
def evolQ (U : T → Module.End K V) (hU : ∀ t g, U t * ρ g = ρ g * U t) (t : T) :
    Module.End K (inv ρ) :=
  (U t).restrict (fun _ hv => mapsTo_inv (U t) (hU t) hv)

theorem evolQ_apply (U : T → Module.End K V) (hU : ∀ t g, U t * ρ g = ρ g * U t) (t : T)
    (v : inv ρ) : (evolQ U hU t v : V) = U t v := rfl

theorem evolQ_mul [Add T] (U : T → Module.End K V) (hU : ∀ t g, U t * ρ g = ρ g * U t)
    (hsg : ∀ s t, U (s + t) = U s * U t) (s t : T) :
    evolQ U hU (s + t) = evolQ U hU s * evolQ U hU t := by
  ext v; simp [evolQ_apply, hsg]

theorem evolQ_one (U : T → Module.End K V) (hU : ∀ t g, U t * ρ g = ρ g * U t) (t₀ : T)
    (h0 : U t₀ = 1) : evolQ U hU t₀ = 1 := by
  ext v; simp [evolQ_apply, h0]

/-- Only the initial data change: `P (U t u₀) = U t (P u₀)`. -/
theorem proj_evol (U : T → Module.End K V) (hU : ∀ t g, U t * ρ g = ρ g * U t) (t : T) (u₀ : V) :
    proj ρ (U t u₀) = U t (proj ρ u₀) := by
  rw [← mul_apply_eq_comp, ← commute_proj (U t) (hU t), mul_apply_eq_comp]

/-- A cover trajectory descends at all times iff its initial datum does. -/
theorem trajectory_inv_iff (U : T → Module.End K V) (hU : ∀ t g, U t * ρ g = ρ g * U t) (t₀ : T)
    (h0 : U t₀ = 1) (u₀ : V) : (∀ t, U t u₀ ∈ inv ρ) ↔ u₀ ∈ inv ρ := by
  refine ⟨fun h => by simpa [h0] using h t₀, fun h t => mapsTo_inv (U t) (hU t) h⟩

/-! ## Eigenspaces and multiplicities -/

/-- The eigenspace `V_β = ker (L − β)` of an equivariant operator is `ρ`-stable. -/
theorem eigen_stable (L : Module.End K V) (hL : ∀ g, L * ρ g = ρ g * L) (β : K) (g : G) (w : V)
    (hw : w ∈ LinearMap.ker (L - β • 1)) : ρ g w ∈ LinearMap.ker (L - β • 1) := by
  have h' : L w = β • w := by
    have := LinearMap.mem_ker.mp hw
    simpa [sub_eq_zero] using this
  rw [LinearMap.mem_ker]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self]
  rw [← mul_apply_eq_comp, hL g, mul_apply_eq_comp, h', map_smul, sub_self]

/-- Evolution commuting with `L` preserves `V_β`. -/
theorem evol_mapsTo_eigen (L U : Module.End K V) (hUL : U * L = L * U) (β : K) (w : V)
    (hw : w ∈ LinearMap.ker (L - β • 1)) : U w ∈ LinearMap.ker (L - β • 1) := by
  have h' : L w = β • w := by
    have := LinearMap.mem_ker.mp hw
    simpa [sub_eq_zero] using this
  rw [LinearMap.mem_ker]
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self]
  rw [← mul_apply_eq_comp, ← hUL, mul_apply_eq_comp, h', map_smul, sub_self]

/-- `P W = W ⊓ Inv ρ` for a `ρ`-stable subspace `W`. -/
theorem map_proj_eq (hG : (Fintype.card G : K) ≠ 0) (W : Submodule K V)
    (hW : ∀ g, ∀ w ∈ W, ρ g w ∈ W) : W.map (proj ρ) = W ⊓ inv ρ := by
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨?_, proj_mem w⟩
    simp only [proj, LinearMap.smul_apply, LinearMap.sum_apply]
    exact W.smul_mem _ (W.sum_mem fun g _ => hW g w hw)
  · rintro ⟨hw, hi⟩
    exact ⟨v, hw, proj_of_mem hG hi⟩

/-- The restriction of the projector to a stable subspace. -/
noncomputable def projW (W : Submodule K V) (hW : ∀ g, ∀ w ∈ W, ρ g w ∈ W) : Module.End K W :=
  (Fintype.card G : K)⁻¹ • ∑ g, (ρ g).restrict (hW g)

lemma projW_apply (W : Submodule K V) (hW : ∀ g, ∀ w ∈ W, ρ g w ∈ W) (w : W) :
    (projW W hW w : V) = proj ρ w := by
  simp [projW, proj, LinearMap.restrict_apply]

/-- **Multiplicity formula**: `dim (P_Γ W) = |G|⁻¹ Σ_g tr(ρ g|_W)`. -/
theorem multiplicity_formula (hG : (Fintype.card G : K) ≠ 0) (W : Submodule K V)
    [FiniteDimensional K W] (hW : ∀ g, ∀ w ∈ W, ρ g w ∈ W) :
    (finrank K (W.map (proj ρ)) : K) =
      (Fintype.card G : K)⁻¹ * ∑ g, LinearMap.trace K W ((ρ g).restrict (hW g)) := by
  have hidem : IsIdempotentElem (projW W hW) := by
    refine LinearMap.ext fun w => Subtype.ext ?_
    simp only [mul_apply_eq_comp, projW_apply]
    rw [← mul_apply_eq_comp, proj_idem hG]
  have htr := LinearMap.IsProj.trace (LinearMap.IsIdempotentElem.isProj_range _ hidem)
  have hrange : (LinearMap.range (projW W hW)).map W.subtype = W.map (proj ρ) := by
    ext v
    constructor
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      exact ⟨w, w.2, (projW_apply W hW w).symm⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨_, ⟨⟨w, hw⟩, rfl⟩, projW_apply W hW ⟨w, hw⟩⟩
  rw [← hrange, Submodule.finrank_map_subtype_eq, ← htr, projW, map_smul, map_sum, smul_eq_mul]

/-- **IRTC (Theorem 4), linear-algebraic content.** -/
theorem irtc (hG : (Fintype.card G : K) ≠ 0) (U : T → Module.End K V)
    (hU : ∀ t g, U t * ρ g = ρ g * U t) (L : Module.End K V) (hL : ∀ g, L * ρ g = ρ g * L)
    (hUL : ∀ t, U t * L = L * U t) (β : K) [FiniteDimensional K (LinearMap.ker (L - β • 1))] :
    proj ρ * proj ρ = proj ρ ∧ LinearMap.range (proj ρ) = inv ρ ∧
    (∀ t, U t * proj ρ = proj ρ * U t) ∧
    (∀ t (v : inv ρ), (evolQ U hU t v : V) = U t v) ∧
    (∀ t u₀, proj ρ (U t u₀) = U t (proj ρ u₀)) ∧
    (LinearMap.ker (L - β • 1)).map (proj ρ) = LinearMap.ker (L - β • 1) ⊓ inv ρ ∧
    (∀ t, ∀ v ∈ (LinearMap.ker (L - β • 1)).map (proj ρ),
      U t v ∈ (LinearMap.ker (L - β • 1)).map (proj ρ)) ∧
    (finrank K ((LinearMap.ker (L - β • 1)).map (proj ρ)) : K) =
      (Fintype.card G : K)⁻¹ * ∑ g, LinearMap.trace K _
        ((ρ g).restrict (eigen_stable L hL β g)) := by
  have hmap := map_proj_eq hG (LinearMap.ker (L - β • 1)) (eigen_stable L hL β)
  refine ⟨proj_idem hG, range_proj hG, fun t => commute_proj (U t) (hU t), evolQ_apply U hU,
    proj_evol U hU, hmap, fun t v hv => ?_, multiplicity_formula hG _ _⟩
  rw [hmap] at hv ⊢
  exact ⟨evol_mapsTo_eigen L (U t) (hUL t) β v hv.1, mapsTo_inv (U t) (hU t) hv.2⟩

end APEX.Archive.W053c

/-! ## A non-vacuous instance: `ℤ/3` acting on `ℚ^{ℤ/3}` by translation -/

namespace APEX.Archive.W053c.Example

open Module APEX.Archive.W053c

abbrev G3 := Multiplicative (ZMod 3)
abbrev V3 := ZMod 3 → ℚ

/-- Translation `(ρ g f)(x) = f(x + g)`. -/
def shift (k : ZMod 3) : Module.End ℚ V3 where
  toFun f x := f (x + k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def ρ3 : G3 →* Module.End ℚ V3 where
  toFun g := shift (Multiplicative.toAdd g)
  map_one' := by ext f x; simp [shift]
  map_mul' g h := by
    refine LinearMap.ext fun f => funext fun x => ?_
    show f (x + Multiplicative.toAdd (g * h)) =
      f (x + Multiplicative.toAdd g + Multiplicative.toAdd h)
    rw [toAdd_mul, add_assoc]

/-- The cyclic discrete Laplacian. -/
def lap : Module.End ℚ V3 where
  toFun f x := f (x + 1) + f (x - 1) - 2 * f x
  map_add' f g := by funext x; simp; ring
  map_smul' c f := by funext x; simp; ring

/-- Explicit (Euler) evolution `U t = 1 + t Δ`. -/
def U (t : ℚ) : Module.End ℚ V3 := 1 + t • lap

theorem lap_equivariant (g : G3) : lap * ρ3 g = ρ3 g * lap := by
  refine LinearMap.ext fun f => funext fun x => ?_
  show f (x + 1 + Multiplicative.toAdd g) + f (x - 1 + Multiplicative.toAdd g) -
      2 * f (x + Multiplicative.toAdd g) =
    f (x + Multiplicative.toAdd g + 1) + f (x + Multiplicative.toAdd g - 1) -
      2 * f (x + Multiplicative.toAdd g)
  rw [show x + 1 + Multiplicative.toAdd g = x + Multiplicative.toAdd g + 1 by ring,
    show x - 1 + Multiplicative.toAdd g = x + Multiplicative.toAdd g - 1 by ring]

theorem U_equivariant (t : ℚ) (g : G3) : U t * ρ3 g = ρ3 g * U t := by
  rw [U, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, lap_equivariant]

theorem U_lap (t : ℚ) : U t * lap = lap * U t := by
  rw [U, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]

theorem card_G3 : (Fintype.card G3 : ℚ) ≠ 0 := by
  rw [Fintype.card_multiplicative, ZMod.card]; norm_num

theorem inv_eq_constants : inv ρ3 = ℚ ∙ (fun _ => (1 : ℚ)) := by
  ext f
  constructor
  · intro hf
    have h1 : ∀ x, f (x + 1) = f x := fun x => congrFun (hf (Multiplicative.ofAdd 1)) x
    have e1 : f 1 = f 0 := by simpa using h1 0
    have e2 : f 2 = f 0 := by
      have := h1 1
      rw [show (1 : ZMod 3) + 1 = 2 from rfl] at this
      rw [this, e1]
    refine Submodule.mem_span_singleton.mpr ⟨f 0, ?_⟩
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, mul_one]
    fin_cases x
    · rfl
    · exact e1.symm
    · exact e2.symm
  · intro hf g
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hf
    funext x; simp [ρ3, shift]

theorem finrank_inv : finrank ℚ (inv ρ3) = 1 := by
  rw [inv_eq_constants]
  exact finrank_span_singleton (fun h => by simpa using congrFun h 0)

/-- The mode `(1, −1, 0)` on `ℤ/3`. -/
def mode : V3 := fun x => if x = 0 then 1 else if x = 1 then -1 else 0

/-- `mode ∈ V_{-3} = ker(Δ + 3)` and `mode ≠ 0` (cover multiplicity of `β = −3` is `≥ 1`). -/
theorem mode_mem : mode ∈ LinearMap.ker (lap - (-3 : ℚ) • 1) ∧ mode ≠ 0 := by
  refine ⟨?_, fun h => by simpa [mode] using congrFun h 0⟩
  have m0 : mode 0 = 1 := rfl
  have m1 : mode 1 = -1 := rfl
  have m2 : mode 2 = 0 := rfl
  rw [LinearMap.mem_ker]
  funext x
  change mode (x + 1) + mode (x - 1) - 2 * mode x - (-3) * mode x = 0
  fin_cases x
  · change mode 1 + mode 2 - 2 * mode 0 - (-3) * mode 0 = 0
    rw [m0, m1, m2]; norm_num
  · change mode 2 + mode 0 - 2 * mode 1 - (-3) * mode 1 = 0
    rw [m0, m1, m2]; norm_num
  · change mode 0 + mode 1 - 2 * mode 2 - (-3) * mode 2 = 0
    rw [m0, m1, m2]; norm_num

/-- On the quotient this eigenvalue disappears: `P V_{-3} = 0`. -/
theorem quotient_kills_mode : (LinearMap.ker (lap - (-3 : ℚ) • 1)).map (proj ρ3) = ⊥ := by
  rw [map_proj_eq card_G3 _ (eigen_stable lap lap_equivariant _), inv_eq_constants,
    eq_bot_iff]
  rintro f ⟨hk, hc⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hc
  have := congrFun (LinearMap.mem_ker.mp hk) 0
  simp [lap] at this
  norm_num at this
  simp only [Submodule.mem_bot]
  funext x; simp [this]

/-- The constant mode survives: `dim P V_0 = 1`. -/
theorem quotient_V0 : finrank ℚ ((LinearMap.ker (lap - (0 : ℚ) • 1)).map (proj ρ3)) = 1 := by
  rw [map_proj_eq card_G3 _ (eigen_stable lap lap_equivariant _), inf_eq_right.mpr, finrank_inv]
  intro f hf
  rw [inv_eq_constants] at hf
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hf
  rw [LinearMap.mem_ker]
  funext x; simp [lap]; norm_num

/-- The trace formula, instantiated: `Σ_g tr ρ(g) = 3 · dim P V = 3`. -/
theorem trace_sum :
    (1 : ℚ) = (Fintype.card G3 : ℚ)⁻¹ * ∑ g, LinearMap.trace ℚ (⊤ : Submodule ℚ V3)
      ((ρ3 g).restrict (fun _ _ => Submodule.mem_top)) := by
  rw [← multiplicity_formula card_G3, Submodule.map_top, range_proj card_G3, finrank_inv]
  norm_num

end APEX.Archive.W053c.Example

