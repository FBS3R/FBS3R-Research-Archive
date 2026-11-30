import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# FBS3R-W059 (2026-07-02, *Hopf-Lifted Ricci-Type Flow on S³: A No-Go for Bounded and Engineered
Forcing, and a Planck-Barrier Invariant Region*)

Audit claim `FBS3R-W059#2` (status OPEN). Original audit text:
«No-go для ограниченного, бесследового и Λ-форсинга; инвариантная область Планк-барьера.»

Setting (paper, λ = 2): Berger metrics `x(σ₁²+σ₂²) + zσ₃²`, `u = z/x`,
`K_B(x,z) = |Rm|² = 4(16x² − 24xz + 11z²)/x⁴` (Prop. 1), unforced flow
`ẋ = −8 + 4z/x`, `ż = −4z²/x²` (Prop. 2), a Berger-preserving forcing adds `(P, Q)` to `(ẋ, ż)`.
Its contribution to `∂_τ K_B` is the directional derivative `dKB x z P Q`.
Coercive inequality (eq. 2): contribution `≤ −γ K^{3/2} + A K + B` with `γ > C₃ = 4/√3`.

## Proved
* `hasDerivAt_KB`: along any curve with `ẋ = P`, `ż = Q`, `d/dτ K_B = dKB x z P Q` (explicit).
* Table 1 entries: `conformal_contribution` (`(P,Q) = (2Λx, 2Λz)` gives exactly `−4Λ K_B`),
  `traceless_contribution` (`(h, −2zh/x)` gives `−32h(x−z)(4x−11z)/x⁵`, zero at `u = 1`),
  `fibre_contribution` (`(0, μ)` gives `8μ(11z−12x)/x⁴`), `round_reaction`
  (unforced at `z = x`: `96/x³ = (4/√3) K^{3/2}`, i.e. `C₃ = 4/√3`).
* **No-go, Λ and traceless parts (EXACT)**: `not_coercive_round_quadratic`: for every `Λ`
  (`Λ = 0` covers the traceless case, whose round contribution is `0`), every `γ > 0` and all
  `A, B`, the coercive inequality fails at some round configuration (`x` small).
* **No-go, fibre part (DISPROVED)**: the theorem also asserts that a pure fibre forcing with
  `sup |μ| < ∞` never satisfies the coercive inequality on the round direction. False:
  `fibre_coercive_at_round`: for constant `μ > 12`, at every round configuration the fibre
  contribution equals `−γ K^{3/2}` with `γ = μ/(3√3) > 4/√3 = C₃` (coercive with `A = B = 0`), and
  the total `∂_τ K_B = (96 − 8μ)/x³ < 0`. Moreover `fibre_eternal_solution`: for every `v ≥ 2`
  and constant `μ = 8v² − 8v` (bounded), `x(τ) = x₀ + (4v − 8)τ`, `z = v·x` solves the
  fibre-forced Berger ODE for all `τ ≥ 0` with non-increasing `K_B` (`v = 2`, `μ = 16`: a
  stationary Berger metric) — bounded fibre forcing *does* prevent collapse in the reduction.
* **Planck-barrier invariant region (Thm 3, EXACT)**: `barrier_scalar` (one-sided barrier lemma)
  and `planck_barrier_invariant`: if `(x, z)` is `C¹` on `[0,∞)`, the drift of `x` is non-negative
  whenever `x ≤ ℓ_P²` (reflecting barrier), and the forcing keeps `u` from leaving
  `[u₋, u₊]` (`u̇ ≥ 0` when `u ≤ u₋`, `u̇ ≤ 0` when `u ≥ u₊`, on `x ≥ ℓ_P²`), then
  `Ω = {x ≥ ℓ_P², u₋ ≤ z/x ≤ u₊}` is forward invariant and `K_B ≤ 4(11u₊² + 16)/ℓ_P⁴` on it
  (`KB_le_planck`, needs `u₋ ≥ 0`, automatic for metrics since `z > 0`).
  `reflected_drift_barrier`: the projected drift `max(F, 0)` on `{x ≤ ℓ_P²}` satisfies the barrier
  hypothesis.

## Not formalised
Existence of solutions of the reflected (projected) ODE is not proved (the theorem is about every
`C¹` solution); the "bounded forcing" no-go for general bounded `h` (beyond the three classes) and
the PDE/transfer statements of the paper are out of scope of this claim.
-/

namespace APEX.Archive.W059

open Set

/-- `K_B = |Rm|²` of the Berger metric in `x = a²`, `z = c²`. -/
noncomputable def KB (x z : ℝ) : ℝ := 4 * (16 * x ^ 2 - 24 * x * z + 11 * z ^ 2) / x ^ 4

/-- Directional derivative of `K_B` in direction `(P, Q)`. -/
noncomputable def dKB (x z P Q : ℝ) : ℝ :=
  (4 * (32 * x - 24 * z) / x ^ 4 - 16 * (16 * x ^ 2 - 24 * x * z + 11 * z ^ 2) / x ^ 5) * P +
    4 * (22 * z - 24 * x) / x ^ 4 * Q

theorem hasDerivAt_KB (X Z : ℝ → ℝ) (P Q τ : ℝ) (hx : X τ ≠ 0)
    (hX : HasDerivAt X P τ) (hZ : HasDerivAt Z Q τ) :
    HasDerivAt (fun s => KB (X s) (Z s)) (dKB (X τ) (Z τ) P Q) τ := by
  have hn : HasDerivAt (fun s => 4 * (16 * X s ^ 2 - 24 * X s * Z s + 11 * Z s ^ 2))
      (4 * (16 * (2 * X τ * P) - 24 * (P * Z τ + X τ * Q) + 11 * (2 * Z τ * Q))) τ := by
    have h1 := hX.fun_pow 2
    have h2 := hX.fun_mul hZ
    have h3 := hZ.fun_pow 2
    have := (((h1.const_mul 16).sub (h2.const_mul 24)).add (h3.const_mul 11)).const_mul 4
    convert this using 1
    · funext s; simp only [Pi.add_apply, Pi.sub_apply]; ring
    · push_cast; ring
  have hd : HasDerivAt (fun s => X s ^ 4) (4 * X τ ^ 3 * P) τ := by
    simpa using hX.fun_pow 4
  have := hn.div hd (pow_ne_zero 4 hx)
  unfold KB
  convert this using 1
  unfold dKB
  field_simp
  ring

/-! ### Table 1 -/

theorem conformal_contribution (x z Λ : ℝ) (hx : x ≠ 0) :
    dKB x z (2 * Λ * x) (2 * Λ * z) = -4 * Λ * KB x z := by
  unfold dKB KB; field_simp; ring

theorem traceless_contribution (x z h : ℝ) (hx : x ≠ 0) :
    dKB x z h (-(2 * z / x) * h) = -32 * h * (x - z) * (4 * x - 11 * z) / x ^ 5 := by
  unfold dKB; field_simp; ring

theorem traceless_contribution_round (x h : ℝ) (hx : x ≠ 0) : dKB x x h (-(2 * x / x) * h) = 0 := by
  rw [traceless_contribution x x h hx]; ring

theorem fibre_contribution (x z μ : ℝ) (hx : x ≠ 0) :
    dKB x z 0 μ = μ * 8 * (11 * z - 12 * x) / x ^ 4 := by
  unfold dKB; field_simp; ring

theorem KB_round (x : ℝ) (hx : x ≠ 0) : KB x x = 12 / x ^ 2 := by
  unfold KB; field_simp; ring

theorem sqrt_KB_round (x : ℝ) (hx : 0 < x) : √(KB x x) = 2 * √3 / x := by
  rw [KB_round x hx.ne']
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  rw [show (12 : ℝ) / x ^ 2 = (2 * √3 / x) ^ 2 by field_simp; rw [h3]; ring]
  exact Real.sqrt_sq (by positivity)

/-- `K^{3/2}` at the round configuration. -/
theorem KB_pow_three_halves_round (x : ℝ) (hx : 0 < x) :
    KB x x * √(KB x x) = 24 * √3 / x ^ 3 := by
  rw [sqrt_KB_round x hx, KB_round x hx.ne']; field_simp; ring

/-- Unforced reaction at the round configuration: `∂_τ K = 96/x³ = (4/√3) K^{3/2}`. -/
theorem round_reaction (x : ℝ) (hx : 0 < x) :
    dKB x x (-8 + 4 * x / x) (-4 * x ^ 2 / x ^ 2) = 96 / x ^ 3 ∧
    dKB x x (-8 + 4 * x / x) (-4 * x ^ 2 / x ^ 2) = 4 / √3 * (KB x x * √(KB x x)) := by
  have h1 : dKB x x (-8 + 4 * x / x) (-4 * x ^ 2 / x ^ 2) = 96 / x ^ 3 := by
    unfold dKB; field_simp; ring
  refine ⟨h1, ?_⟩
  rw [h1, KB_pow_three_halves_round x hx]
  have h3 : (0 : ℝ) < √3 := by positivity
  field_simp; ring

/-! ### No-go for constant `Λ` and traceless forcing (round direction) -/

/-- A contribution of the form `−4Λ K_B` (constant-`Λ` conformal; `Λ = 0` is the traceless
round value) never satisfies the coercive inequality on the round direction. -/
theorem not_coercive_round_quadratic (Λ γ A B : ℝ) (hγ : 0 < γ) :
    ∃ x : ℝ, 0 < x ∧
      -γ * (KB x x * √(KB x x)) + A * KB x x + B < -4 * Λ * KB x x := by
  set M := |48 * Λ| + |12 * A| + |B| + 1 with hM
  set s := 24 * √3 * γ with hs
  have hspos : 0 < s := by positivity
  set r := max 1 (M / s) with hr
  have hr1 : 1 ≤ r := le_max_left _ _
  have hrM : M ≤ s * r := by
    have := le_max_right 1 (M / s); rw [div_le_iff₀ hspos] at this; linarith
  refine ⟨1 / r, by positivity, ?_⟩
  have hx : (0 : ℝ) < 1 / r := by positivity
  rw [KB_pow_three_halves_round _ hx, KB_round _ hx.ne']
  have e1 : (24 * √3 / (1 / r) ^ 3) = 24 * √3 * r ^ 3 := by field_simp
  have e2 : (12 / (1 / r) ^ 2) = 12 * r ^ 2 := by field_simp
  rw [e1, e2]
  have hr2 : 1 ≤ r ^ 2 := by nlinarith
  have hB : B ≤ |B| * r ^ 2 := by
    have := le_abs_self B; have := abs_nonneg B; nlinarith
  have hA : 12 * A * r ^ 2 ≤ |12 * A| * r ^ 2 :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have hL : (48 * Λ) * r ^ 2 ≤ |48 * Λ| * r ^ 2 :=
    mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have hmain : M * r ^ 2 ≤ s * r ^ 3 := by
    have : M * r ^ 2 ≤ (s * r) * r ^ 2 := mul_le_mul_of_nonneg_right hrM (by positivity)
    nlinarith
  have e3 : γ * (24 * √3 * r ^ 3) = s * r ^ 3 := by rw [hs]; ring
  have e4 : M * r ^ 2 = |48 * Λ| * r ^ 2 + |12 * A| * r ^ 2 + |B| * r ^ 2 + r ^ 2 := by
    rw [hM]; ring
  have e5 : A * (12 * r ^ 2) = 12 * A * r ^ 2 := by ring
  have e6 : -4 * Λ * (12 * r ^ 2) = -((48 * Λ) * r ^ 2) := by ring
  rw [neg_mul, e3, e5, e6]
  linarith

/-! ### The fibre part of the no-go is false -/

/-- **Counterexample to the fibre no-go.** For constant `μ > 12`, the fibre contribution at
every round configuration is exactly `−γ K^{3/2}` with `γ = μ/(3√3) > C₃ = 4/√3`, and the total
`∂_τ K_B` (unforced + fibre) is `(96 − 8μ)/x³ < 0`. -/
theorem fibre_coercive_at_round (μ : ℝ) (hμ : 12 < μ) :
    4 / √3 < μ / (3 * √3) ∧
    ∀ x : ℝ, 0 < x →
      dKB x x 0 μ = -(μ / (3 * √3)) * (KB x x * √(KB x x)) ∧
      dKB x x (-8 + 4 * x / x) (-4 * x ^ 2 / x ^ 2 + μ) = (96 - 8 * μ) / x ^ 3 ∧
      dKB x x (-8 + 4 * x / x) (-4 * x ^ 2 / x ^ 2 + μ) < 0 := by
  have h3 : (0 : ℝ) < √3 := by positivity
  have h33 := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  refine ⟨?_, fun x hx => ?_⟩
  · rw [div_lt_div_iff₀ h3 (by positivity)]; nlinarith
  · have htot : dKB x x (-8 + 4 * x / x) (-4 * x ^ 2 / x ^ 2 + μ) = (96 - 8 * μ) / x ^ 3 := by
      unfold dKB; field_simp; ring
    refine ⟨?_, htot, ?_⟩
    · rw [fibre_contribution x x μ hx.ne', KB_pow_three_halves_round x hx]
      field_simp; norm_num
    · rw [htot]; apply div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- **Eternal fibre-forced Berger flows.** For `v ≥ 2`, constant fibre forcing
`μ = 8v² − 8v`, `x(τ) = x₀ + (4v−8)τ`, `z(τ) = v·x(τ)` solves `ẋ = −8 + 4z/x`,
`ż = −4z²/x² + μ` for all `τ ≥ 0`, with `x ≥ x₀ > 0` and `K_B(τ) ≤ K_B(0)`. -/
theorem fibre_eternal_solution (v x₀ : ℝ) (hv : 2 ≤ v) (hx₀ : 0 < x₀) :
    let X := fun τ : ℝ => x₀ + (4 * v - 8) * τ
    let Z := fun τ : ℝ => v * (x₀ + (4 * v - 8) * τ)
    ∀ τ : ℝ, 0 ≤ τ →
      x₀ ≤ X τ ∧
      HasDerivAt X (-8 + 4 * Z τ / X τ) τ ∧
      HasDerivAt Z (-4 * Z τ ^ 2 / X τ ^ 2 + (8 * v ^ 2 - 8 * v)) τ ∧
      KB (X τ) (Z τ) ≤ KB (X 0) (Z 0) := by
  intro X Z τ hτ
  have hc : 0 ≤ 4 * v - 8 := by linarith
  have hXτ : x₀ ≤ X τ := by simp only [X]; nlinarith
  have hXpos : 0 < X τ := lt_of_lt_of_le hx₀ hXτ
  have hdX : HasDerivAt X (4 * v - 8) τ := by
    have h := ((hasDerivAt_id τ).const_mul (4 * v - 8)).const_add x₀
    rw [mul_one] at h; exact h
  refine ⟨hXτ, ?_, ?_, ?_⟩
  · convert hdX using 1
    simp only [Z, X]; field_simp; (try ring)
  · have := hdX.const_mul v
    convert this using 1
    simp only [Z, X]; field_simp; ring
  · simp only [X, Z, mul_zero, add_zero]
    have hk : ∀ y : ℝ, y ≠ 0 → KB y (v * y) = 4 * (16 - 24 * v + 11 * v ^ 2) / y ^ 2 := by
      intro y hy; unfold KB; field_simp; (try ring)
    rw [hk _ hXpos.ne', hk _ hx₀.ne']
    apply div_le_div_of_nonneg_left (by nlinarith) (by positivity)
    nlinarith

/-! ### Planck-barrier invariant region -/

/-- One-sided barrier lemma: if `Y` is differentiable on `[0,∞)`, `Y 0 ≥ b`, and `Ẏ ≥ 0`
whenever `Y ≤ b`, then `Y ≥ b` on `[0,∞)`. -/
theorem barrier_scalar (Y Y' : ℝ → ℝ) (b : ℝ) (hd : ∀ t, 0 ≤ t → HasDerivAt Y (Y' t) t)
    (h0 : b ≤ Y 0) (hbar : ∀ t, 0 ≤ t → Y t ≤ b → 0 ≤ Y' t) : ∀ t, 0 ≤ t → b ≤ Y t := by
  intro t1 ht1
  by_contra hlt
  push Not at hlt
  have hcont : ContinuousOn Y (Icc 0 t1) := fun t ht =>
    (hd t ht.1).continuousAt.continuousWithinAt
  set S := Icc 0 t1 ∩ Y ⁻¹' (Ici b) with hSdef
  have hS : IsClosed S := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hne : S.Nonempty := ⟨0, ⟨⟨le_rfl, ht1⟩, h0⟩⟩
  have hbdd : BddAbove S := ⟨t1, fun t ht => ht.1.2⟩
  set s := sSup S with hsdef
  have hsS : s ∈ S := hS.csSup_mem hne hbdd
  have hYs : b ≤ Y s := hsS.2
  have hs0 : 0 ≤ s := hsS.1.1
  have hst : s < t1 := by
    rcases lt_or_eq_of_le hsS.1.2 with h | h
    · exact h
    · rw [h] at hYs; linarith
  have hbelow : ∀ t ∈ Ioc s t1, Y t < b := by
    intro t ht
    by_contra hc
    push Not at hc
    have : t ≤ s := le_csSup hbdd ⟨⟨by linarith [ht.1], ht.2⟩, hc⟩
    linarith [ht.1]
  have hmono : MonotoneOn Y (Icc s t1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := Y') (convex_Icc s t1)
    · exact hcont.mono (Icc_subset_Icc hs0 le_rfl)
    · intro t ht
      rw [interior_Icc] at ht
      exact (hd t (by linarith [ht.1])).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact hbar t (by linarith [ht.1]) (hbelow t ⟨ht.1, ht.2.le⟩).le
  have := hmono ⟨le_rfl, hst.le⟩ ⟨hst.le, le_rfl⟩ hst.le
  linarith

/-- The Planck bound on `Ω`. -/
theorem KB_le_planck (ℓ x z uH : ℝ) (hℓ : 0 < ℓ) (hx : ℓ ^ 2 ≤ x) (hu0 : 0 ≤ z / x)
    (huH : z / x ≤ uH) : KB x z ≤ 4 * (11 * uH ^ 2 + 16) / ℓ ^ 4 := by
  have hxpos : 0 < x := lt_of_lt_of_le (by positivity) hx
  set u := z / x with hu
  have hz : z = u * x := by rw [hu]; (try field_simp)
  have hk : KB x z = 4 * (16 - 24 * u + 11 * u ^ 2) / x ^ 2 := by
    rw [hz]; unfold KB; field_simp; (try ring)
  rw [hk]
  have huu : u ^ 2 ≤ uH ^ 2 := by nlinarith
  calc 4 * (16 - 24 * u + 11 * u ^ 2) / x ^ 2 ≤ 4 * (11 * uH ^ 2 + 16) / x ^ 2 :=
        div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg x)
    _ ≤ 4 * (11 * uH ^ 2 + 16) / ℓ ^ 4 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)

/-- **W059 Thm 3 (Planck-barrier invariant region).** -/
theorem planck_barrier_invariant (X Z X' Z' : ℝ → ℝ) (ℓ uL uH : ℝ) (hℓ : 0 < ℓ) (huL : 0 ≤ uL)
    (hX : ∀ t, 0 ≤ t → HasDerivAt X (X' t) t) (hZ : ∀ t, 0 ≤ t → HasDerivAt Z (Z' t) t)
    (hX0 : ℓ ^ 2 ≤ X 0) (hu0 : uL ≤ Z 0 / X 0 ∧ Z 0 / X 0 ≤ uH)
    (hbarX : ∀ t, 0 ≤ t → X t ≤ ℓ ^ 2 → 0 ≤ X' t)
    (hbarL : ∀ t, 0 ≤ t → ℓ ^ 2 ≤ X t → Z t / X t ≤ uL → 0 ≤ Z' t * X t - Z t * X' t)
    (hbarH : ∀ t, 0 ≤ t → ℓ ^ 2 ≤ X t → uH ≤ Z t / X t → Z' t * X t - Z t * X' t ≤ 0) :
    ∀ t, 0 ≤ t → ℓ ^ 2 ≤ X t ∧ uL ≤ Z t / X t ∧ Z t / X t ≤ uH ∧
      KB (X t) (Z t) ≤ 4 * (11 * uH ^ 2 + 16) / ℓ ^ 4 := by
  have hXinv := barrier_scalar X X' (ℓ ^ 2) hX hX0 hbarX
  have hpos : ∀ t, 0 ≤ t → 0 < X t := fun t ht =>
    lt_of_lt_of_le (by positivity) (hXinv t ht)
  set U' : ℝ → ℝ := fun t => (Z' t * X t - Z t * X' t) / X t ^ 2 with hU'
  have hU : ∀ t, 0 ≤ t → HasDerivAt (fun s => Z s / X s) (U' t) t := fun t ht =>
    (hZ t ht).div (hX t ht) (hpos t ht).ne'
  have hlow := barrier_scalar (fun s => Z s / X s) U' uL hU hu0.1 (fun t ht hle =>
    div_nonneg (hbarL t ht (hXinv t ht) hle) (sq_nonneg _))
  have hup := barrier_scalar (fun s => -(Z s / X s)) (fun t => -U' t) (-uH)
    (fun t ht => (hU t ht).neg) (by linarith [hu0.2]) (fun t ht hle => by
      have h1 : uH ≤ Z t / X t := by linarith
      have := hbarH t ht (hXinv t ht) h1
      have : U' t ≤ 0 := div_nonpos_of_nonpos_of_nonneg this (sq_nonneg _)
      linarith)
  intro t ht
  have h1 := hlow t ht
  have h2 : Z t / X t ≤ uH := by have := hup t ht; linarith
  exact ⟨hXinv t ht, h1, h2, KB_le_planck ℓ (X t) (Z t) uH hℓ (hXinv t ht) (le_trans huL h1) h2⟩

/-- The reflecting (projected) drift `F̃ = max(F, 0)` on `{x ≤ ℓ²}` satisfies the barrier
hypothesis of `planck_barrier_invariant`, whatever the unprojected drift `F` is. -/
theorem reflected_drift_barrier (ℓ x F : ℝ) :
    x ≤ ℓ ^ 2 → 0 ≤ (if x ≤ ℓ ^ 2 then max F 0 else F) := by
  intro h; rw [if_pos h]; exact le_max_right _ _

end APEX.Archive.W059

