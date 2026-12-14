import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Kasner exponents and the BKL bounce law (APEX-COS-8)

**Status: KNOWN_RESULT (Kasner 1921; Lifshitz–Khalatnikov 1963; Belinskii–Khalatnikov–Lifshitz 1970),
formalized as real algebra.**

Physics context (not formalized): near a generic spacelike singularity of general relativity the
BKL picture says that the metric behaves, point by point, like a vacuum Kasner metric
`ds² = −dt² + Σ t^{2pᵢ} dxᵢ²` with exponents on the *Kasner circle*

  `p₁ + p₂ + p₃ = 1`,  `p₁² + p₂² + p₃² = 1`,

and that the exponents jump ("bounce") by a fixed rational law. Whether the BKL picture is
correct for generic singularities is OPEN; what is proved here is the exact algebra that the
picture rests on.

## Main results
* `kasner_bounds`: on the Kasner circle every exponent lies in `[−1/3, 1]`.
* `kasner_sigma_two`: `p₁p₂ + p₁p₃ + p₂p₃ = 0`; `kasner_exists_nonpos`: some exponent is `≤ 0`
  (one direction always contracts or stays still — the source of the oscillations).
* `kasnerU_on_circle`: Lifshitz–Khalatnikov parametrization `p(u)` lies on the circle for every real `u`.
* `kasnerU_order`: for `u ≥ 1`, `p₁(u) ≤ 0 ≤ p₂(u) ≤ p₃(u)`.
* `kasner_surj`: every point of the Kasner circle with `p₁ < 0 ≤ p₂ ≤ p₃` equals `p(u)` with
  `u = p₃/p₂ ≥ 1`.
* `bounce_on_circle`: the BKL bounce law maps the Kasner circle to itself.
* `bounce_eq_shift`: in the `u`-parametrization the bounce is exactly `u ↦ u − 1` with the two smallest
  exponents exchanged — the "epoch" step of the BKL map, whose era-to-era part is the Gauss map
  `x ↦ {1/x}` of continued fractions.
-/

namespace APEX.Cosmology.Kasner

/-- The Kasner circle. -/
def OnCircle (p₁ p₂ p₃ : ℝ) : Prop := p₁ + p₂ + p₃ = 1 ∧ p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 = 1

theorem kasner_sigma_two {p₁ p₂ p₃ : ℝ} (h : OnCircle p₁ p₂ p₃) :
    p₁ * p₂ + p₁ * p₃ + p₂ * p₃ = 0 := by
  obtain ⟨h1, h2⟩ := h
  have : (p₁ + p₂ + p₃) ^ 2 = 1 := by rw [h1]; norm_num
  nlinarith

theorem kasner_bound_one {p₁ p₂ p₃ : ℝ} (h : OnCircle p₁ p₂ p₃) :
    -1 / 3 ≤ p₁ ∧ p₁ ≤ 1 := by
  obtain ⟨h1, h2⟩ := h
  have hs : p₂ + p₃ = 1 - p₁ := by linarith
  have hq : p₂ ^ 2 + p₃ ^ 2 = 1 - p₁ ^ 2 := by linarith
  have key : (1 - p₁) ^ 2 ≤ 2 * (1 - p₁ ^ 2) := by
    rw [← hs, ← hq]; nlinarith [sq_nonneg (p₂ - p₃)]
  constructor <;> nlinarith

theorem kasner_bounds {p₁ p₂ p₃ : ℝ} (h : OnCircle p₁ p₂ p₃) :
    (-1 / 3 ≤ p₁ ∧ p₁ ≤ 1) ∧ (-1 / 3 ≤ p₂ ∧ p₂ ≤ 1) ∧ (-1 / 3 ≤ p₃ ∧ p₃ ≤ 1) := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨kasner_bound_one ⟨h1, h2⟩, kasner_bound_one (p₂ := p₁) (p₃ := p₃) ⟨by linarith, by linarith⟩,
    kasner_bound_one (p₂ := p₁) (p₃ := p₂) ⟨by linarith, by linarith⟩⟩

theorem kasner_exists_nonpos {p₁ p₂ p₃ : ℝ} (h : OnCircle p₁ p₂ p₃) :
    p₁ ≤ 0 ∨ p₂ ≤ 0 ∨ p₃ ≤ 0 := by
  by_contra hc
  push Not at hc
  obtain ⟨a, b, c⟩ := hc
  have := kasner_sigma_two h
  nlinarith [mul_pos a b, mul_pos a c, mul_pos b c]

/-- Denominator of the Lifshitz–Khalatnikov parametrization. -/
def den (u : ℝ) : ℝ := 1 + u + u ^ 2

theorem den_pos (u : ℝ) : 0 < den u := by
  unfold den; nlinarith [sq_nonneg (u + 1 / 2)]

noncomputable def k₁ (u : ℝ) : ℝ := -u / den u
noncomputable def k₂ (u : ℝ) : ℝ := (1 + u) / den u
noncomputable def k₃ (u : ℝ) : ℝ := u * (1 + u) / den u

theorem kasnerU_on_circle (u : ℝ) : OnCircle (k₁ u) (k₂ u) (k₃ u) := by
  have hd := (den_pos u).ne'
  unfold OnCircle k₁ k₂ k₃
  constructor
  · field_simp; unfold den; ring
  · field_simp; unfold den; ring

theorem kasnerU_order {u : ℝ} (hu : 1 ≤ u) : k₁ u ≤ 0 ∧ 0 ≤ k₂ u ∧ k₂ u ≤ k₃ u := by
  have hd := den_pos u
  unfold k₁ k₂ k₃
  refine ⟨?_, ?_, ?_⟩
  · exact div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
  · exact div_nonneg (by linarith) hd.le
  · apply div_le_div_of_nonneg_right _ hd.le
    nlinarith

theorem kasner_surj {p₁ p₂ p₃ : ℝ} (h : OnCircle p₁ p₂ p₃) (h1 : p₁ < 0) (_h12 : p₁ ≤ p₂)
    (h23 : p₂ ≤ p₃) :
    0 < p₂ ∧ 1 ≤ p₃ / p₂ ∧ p₁ = k₁ (p₃ / p₂) ∧ p₂ = k₂ (p₃ / p₂) ∧ p₃ = k₃ (p₃ / p₂) := by
  have hσ := kasner_sigma_two h
  obtain ⟨hs, hq⟩ := h
  have hp2 : 0 < p₂ := by
    by_contra hc
    push Not at hc
    -- p₁ < 0, p₂ ≤ 0 ⇒ p₃ ≥ 1, and σ₂ = 0 forces p₂ = 0, p₁ = 0
    have hp3 : p₃ = 1 - p₁ - p₂ := by linarith
    subst hp3
    nlinarith [mul_nonneg (neg_nonneg.mpr h1.le) (neg_nonneg.mpr hc)]
  have hu : 1 ≤ p₃ / p₂ := by rw [le_div_iff₀ hp2]; linarith
  refine ⟨hp2, hu, ?_⟩
  -- with u = p₃/p₂: p₃ = u p₂, σ₂ = 0 gives p₁ (1+u) = - u p₂, sum gives p₂ = (1+u)/den u
  set u := p₃ / p₂ with hu_def
  have hp3 : p₃ = u * p₂ := by rw [hu_def]; field_simp
  have hd := den_pos u
  have e1 : p₁ * (1 + u) = -(u * p₂) := by
    have : p₂ * (p₁ * (1 + u) + u * p₂) = 0 := by rw [hp3] at hσ; linarith [hσ]
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 hp2.ne'
    · linarith
  have hu1 : 0 < 1 + u := by linarith
  have ep1 : p₁ = -(u * p₂) / (1 + u) := by field_simp; linarith
  have ep2 : p₂ = (1 + u) / den u := by
    have hsum : p₁ + p₂ + u * p₂ = 1 := by rw [← hp3]; exact hs
    rw [ep1] at hsum
    field_simp at hsum
    unfold den
    field_simp
    linarith [hsum]
  refine ⟨?_, ep2, ?_⟩
  · rw [ep1, ep2]; unfold k₁; field_simp
  · rw [hp3, ep2]; unfold k₃; field_simp

/-- The BKL bounce law (`p_l` the negative exponent). -/
noncomputable def bounce (pl pm pn : ℝ) : ℝ × ℝ × ℝ :=
  (-pl / (1 + 2 * pl), (pm + 2 * pl) / (1 + 2 * pl), (pn + 2 * pl) / (1 + 2 * pl))

theorem bounce_on_circle {pl pm pn : ℝ} (h : OnCircle pl pm pn) :
    OnCircle (bounce pl pm pn).1 (bounce pl pm pn).2.1 (bounce pl pm pn).2.2 := by
  have hb := (kasner_bound_one h).1
  have hne : 1 + 2 * pl ≠ 0 := by intro h0; linarith
  have hσ := kasner_sigma_two h
  obtain ⟨hs, hq⟩ := h
  unfold bounce OnCircle
  simp only
  constructor
  · rw [← add_div, ← add_div, div_eq_one_iff_eq hne]
    linear_combination hs
  · rw [div_pow, div_pow, div_pow, ← add_div, ← add_div,
      div_eq_one_iff_eq (pow_ne_zero 2 hne)]
    linear_combination hq + 4 * pl * hs

/-- One BKL epoch: the bounce sends `p(u)` to `p(u−1)` with the first two exponents swapped. -/
theorem bounce_eq_shift (u : ℝ) :
    bounce (k₁ u) (k₂ u) (k₃ u) = (k₂ (u - 1), k₁ (u - 1), k₃ (u - 1)) := by
  have hd := (den_pos u).ne'
  have hd' := (den_pos (u - 1)).ne'
  have hden : den (u - 1) = u ^ 2 - u + 1 := by unfold den; ring
  have h12 : 1 + 2 * k₁ u = (u ^ 2 - u + 1) / den u := by
    unfold k₁; field_simp; unfold den; ring
  have hne : u ^ 2 - u + 1 ≠ 0 := by rw [← hden]; exact hd'
  unfold bounce
  rw [h12]
  unfold k₁ k₂ k₃
  rw [hden]
  simp only [Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

end APEX.Cosmology.Kasner
