import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Finite past and the Hubble-time bound under the strong energy condition (APEX-COS-4)

**Status: KNOWN_RESULT (textbook FLRW cosmology), formalized here.**

For an FLRW universe the Raychaudhuri (second Friedmann) equation reads
`ä / a = −(4πG/3)(ρ + 3p) + Λ/3`. If the strong energy condition `ρ + 3p ≥ 0` holds and `Λ ≤ 0`
(or more generally whenever `ä ≤ 0`), then `a` is concave in cosmic time. The *physics* step
(Einstein equations ⇒ concavity) is taken as a hypothesis; this file proves the *mathematical*
consequence for any concave scale factor, with no smoothness assumptions beyond differentiability
at the present time `t₀`.

## Main results
* `scale_factor_le_tangent`: `a t ≤ a t₀ + ȧ(t₀) (t − t₀)` for `t ≤ t₀`.
* `finite_past`: with `H₀ = ȧ(t₀)/a(t₀) > 0`, `a (t₀ − 1/H₀) ≤ 0`: an expanding, decelerating
  universe cannot have had positive scale factor for longer than one Hubble time.
* `age_le_hubble_time`: if `a > 0` on `(T, t₀]` then `t₀ − T ≤ 1/H₀` (age bound).
* `age_bound_sharp`: the coasting (Milne-like) linear solution attains equality.

**Not claimed:** anything about the real Universe, where `Λ > 0` violates the hypothesis at late
times (the measured age ≈ 0.95/H₀ is consistent with but not implied by this bound), and nothing
about quantum gravity resolving the singularity.
-/

namespace APEX.Cosmology.FinitePast

open Set

variable {a : ℝ → ℝ} {t₀ a' : ℝ}

theorem scale_factor_le_tangent (hconc : ConcaveOn ℝ (Iic t₀) a) (hd : HasDerivAt a a' t₀)
    {t : ℝ} (ht : t ≤ t₀) : a t ≤ a t₀ + a' * (t - t₀) := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp
  have h := hconc.le_slope_of_hasDerivAt (mem_Iic.mpr ht) (mem_Iic.mpr le_rfl) hlt hd
  rw [slope_def_field, le_div_iff₀ (by linarith)] at h
  nlinarith

/-- **Finite past.** Expanding (`ȧ(t₀) = H₀ a(t₀)`, `H₀ > 0`) and decelerating (concave) on
`(−∞, t₀]` ⇒ the scale factor reaches `0` no later than one Hubble time ago. -/
theorem finite_past (hconc : ConcaveOn ℝ (Iic t₀) a) {H₀ : ℝ} (hH : 0 < H₀)
    (hd : HasDerivAt a (H₀ * a t₀) t₀) : a (t₀ - 1 / H₀) ≤ 0 := by
  have h := scale_factor_le_tangent hconc hd (t := t₀ - 1 / H₀) (by
    have : 0 < 1 / H₀ := by positivity
    linarith)
  have : a t₀ + H₀ * a t₀ * (t₀ - 1 / H₀ - t₀) = 0 := by field_simp; ring
  linarith

/-- **Age bound.** If moreover `a > 0` on `(T, t₀]`, then `t₀ − T ≤ 1/H₀`. -/
theorem age_le_hubble_time (hconc : ConcaveOn ℝ (Iic t₀) a) {H₀ T : ℝ} (hH : 0 < H₀)
    (hd : HasDerivAt a (H₀ * a t₀) t₀) (hpos : ∀ t, T < t → t ≤ t₀ → 0 < a t) :
    t₀ - T ≤ 1 / H₀ := by
  by_contra hc
  rw [not_le] at hc
  have h1 := finite_past hconc hH hd
  have h0 : 0 < 1 / H₀ := by positivity
  have h2 := hpos (t₀ - 1 / H₀) (by linarith) (by linarith)
  linarith

/-- **Sharpness.** The linear (coasting) scale factor `a(t) = a₀ (1 + H₀ (t − t₀))` is concave,
has Hubble rate `H₀` today and vanishes exactly at `t₀ − 1/H₀`. -/
theorem age_bound_sharp (a₀ H₀ : ℝ) (hH : 0 < H₀) :
    let a : ℝ → ℝ := fun t => a₀ * (1 + H₀ * (t - t₀))
    ConcaveOn ℝ (Iic t₀) a ∧ HasDerivAt a (H₀ * a t₀) t₀ ∧ a (t₀ - 1 / H₀) = 0 := by
  intro a
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨convex_Iic _, fun x _ y _ p q _ _ hpq => ?_⟩
    simp only [a, smul_eq_mul]
    have : q = 1 - p := by linarith
    subst this; ring_nf; rfl
  · have : HasDerivAt a (a₀ * (H₀ * 1)) t₀ :=
      (((hasDerivAt_id t₀).sub_const t₀).const_mul H₀ |>.const_add 1).const_mul a₀
    simpa [a, mul_comm, mul_left_comm, mul_assoc] using this
  · simp only [a]; field_simp; ring

end APEX.Cosmology.FinitePast
