import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# FBS3R-W083#1 — thin-layer spectrum; conditional two-shell curvature reconstruction

Paper: *Field Reconstruction and Curvature Identifiability from Spherical Maps in a Closed
Spatial Geometry* (2026-09-11), Thm "Conditional two-shell curvature reconstruction" and
Thm "Complete thin-layer spectrum".

## Model inputs
* Field representation (paper eq. (poly)): `u = Σ_{ℓ,m} (sin θ)^ℓ p_{ℓm}(cos θ) Y_{ℓm}`; in the
  top sector `ℓ = L` of the complete band only `n = L` contributes, so shell `j` measures
  `b_j = a · sin^L(d_j/R) · x` (`a = a_{LL}`, `x` the realisation vector).  (Cf. W083b.)
* Layer norm: `‖A_ε u‖² = Σ_{ℓm} ∫_{-1}^{1} w(s) |(sin θ)^ℓ p_{ℓm}(cos θ)|² ds`, `θ = χ₀+εs`
  (orthonormality of `Y_{ℓm}` in `L²(S², dσ)` is the input turning the angular integral into the
  sum over sectors).

## Proved (no sorry, standard axioms)
Two-shell theorem (**exact**):
* `fk_strictAnti`: `f_κ(x) = sin(κx)/sin x` is strictly decreasing on `(0, π/κ]` (`κ > 1`), via
  `N(x) = sin κx cos x − κ cos κx sin x > 0` (`Nk_pos`).
* `fk_surj`: every `y ∈ (0, κ)` is a value of `f_κ` on `(0, π/κ)` (`f_κ(0⁺) = κ` through the bound
  `fk_lower`, `f_κ(π/κ) = 0`, IVT).
* `radius_existsUnique`: for `0 < d₁ < d₂`, `L ≥ 1`, `0 < g < κ^L` (⟺ `0 < g^{1/L} < κ`):
  exactly one `R > d₂/π` with `[sin(d₂/R)/sin(d₁/R)]^L = g`.
* `two_shell_reconstruction`: `b₂ = g(R₀) b₁`, `⟨b₁,b₂⟩/‖b₁‖² = g(R₀)`, and `R₀` is the unique
  admissible radius reproducing the measured ratio — independent of `x` and of the amplitude.
* `closed_form_kappa_two`: for `d₂ = 2d₁`, `R = d₁ / arccos(g^{1/L}/2)`.
Thin layer (**partial**):
* `layer_injective_sector`, `layer_injective`: `A_ε` is injective for every admissible `ε`
  and every integrable weight `w ≥ 0` positive a.e. on some subinterval (exact statement of the
  first sentence of the theorem).
* `layer_upper`: the profile `(sin θ)^ℓ (cos θ − cos χ₀)^k` has layer norm `≤ ε^{2k} ∫w`
  (upper half `O(ε^{2k})` of the scaling law, branch by branch).
* `thin_multiplicity`: `Σ_{ℓ=0}^{L−k}(2ℓ+1) = (L−k+1)²` (multiplicity count).

## Not proved
* The lower bounds `λ_{ℓk}(ε) = Ω(ε^{2k})` (needs uniform positivity of the moment matrices and
  the Courant–Fischer min–max principle, not available here), the weakest-branch coefficient
  `sin^{2L}χ₀ h_L(w)/J_L(cos χ₀)`, and the closed forms for `h_L(1/2)` and `J_L(c)`.
-/

namespace APEX.Archive.W083c

open Real Set

/-! ## The sine ratio `f_κ(x) = sin(κx)/sin x` -/

variable {κ : ℝ}

/-- Numerator of `−f_κ'` (times `sin² x`): `N(x) = sin κx cos x − κ cos κx sin x`. -/
noncomputable def Nk (κ x : ℝ) : ℝ := Real.sin (κ * x) * Real.cos x - κ * Real.cos (κ * x) * Real.sin x

lemma hasDerivAt_Nk (κ x : ℝ) :
    HasDerivAt (Nk κ) ((κ ^ 2 - 1) * Real.sin (κ * x) * Real.sin x) x := by
  have h1 : HasDerivAt (fun y => κ * y) κ x := by simpa using (hasDerivAt_id x).const_mul κ
  have hs := h1.sin
  have hc := h1.cos
  have := (hs.mul (Real.hasDerivAt_cos x)).sub ((hc.const_mul κ).mul (Real.hasDerivAt_sin x))
  convert this using 1
  · funext z; simp [Nk]
  · ring

lemma sin_pos_of_lt (hκ : 1 < κ) {x : ℝ} (hx0 : 0 < x) (hx : x < π / κ) :
    0 < Real.sin (κ * x) ∧ 0 < Real.sin x := by
  have hk0 : 0 < κ := by linarith
  have h1 : κ * x < π := by rw [lt_div_iff₀ hk0] at hx; linarith
  have h2 : x < π := by nlinarith
  exact ⟨Real.sin_pos_of_pos_of_lt_pi (by positivity) h1, Real.sin_pos_of_pos_of_lt_pi hx0 h2⟩

/-- `N > 0` on `(0, π/κ)` (`N(0) = 0`, `N' = (κ²−1) sin κx sin x > 0`). -/
lemma Nk_pos (hκ : 1 < κ) {x : ℝ} (hx0 : 0 < x) (hx : x < π / κ) : 0 < Nk κ x := by
  have hmono : StrictMonoOn (Nk κ) (Icc 0 (π / κ)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun y _ => (hasDerivAt_Nk κ y).continuousAt.continuousWithinAt
    · intro y hy
      rw [interior_Icc] at hy
      rw [(hasDerivAt_Nk κ y).deriv]
      obtain ⟨h1, h2⟩ := sin_pos_of_lt hκ hy.1 hy.2
      have : 0 < κ ^ 2 - 1 := by nlinarith
      positivity
  have hk0 : 0 < κ := by linarith
  have := hmono ⟨le_refl 0, by positivity⟩ ⟨hx0.le, hx.le⟩ hx0
  have h0 : Nk κ 0 = 0 := by simp [Nk]
  linarith

/-- The sine ratio. -/
noncomputable def fk (κ x : ℝ) : ℝ := Real.sin (κ * x) / Real.sin x

/-- **Monotonicity (paper (monotonic))**: `f_κ` is strictly decreasing on `(0, π/κ]`. -/
theorem fk_strictAnti (hκ : 1 < κ) : StrictAntiOn (fk κ) (Ioc 0 (π / κ)) := by
  have hk0 : 0 < κ := by linarith
  have hsin : ∀ y ∈ Ioc 0 (π / κ), Real.sin y ≠ 0 := by
    intro y hy
    have : y < π := lt_of_le_of_lt hy.2 (div_lt_self Real.pi_pos hκ)
    exact (Real.sin_pos_of_pos_of_lt_pi hy.1 this).ne'
  have hd : ∀ y, Real.sin y ≠ 0 → HasDerivAt (fk κ)
      ((κ * Real.cos (κ * y) * Real.sin y - Real.sin (κ * y) * Real.cos y) / Real.sin y ^ 2) y := by
    intro y hy
    have h1 : HasDerivAt (fun y => κ * y) κ y := by simpa using (hasDerivAt_id y).const_mul κ
    have hs := h1.sin
    have := hs.div (Real.hasDerivAt_sin y) hy
    convert this using 1
    · funext z; simp [fk]
    · ring
  apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
  · exact fun y hy => (hd y (hsin y hy)).continuousAt.continuousWithinAt
  · intro y hy
    rw [interior_Ioc] at hy
    have hy' : y ∈ Ioc 0 (π / κ) := ⟨hy.1, hy.2.le⟩
    rw [(hd y (hsin y hy')).deriv]
    have hN := Nk_pos hκ hy.1 hy.2
    have hs2 : 0 < Real.sin y ^ 2 := by have := hsin y hy'; positivity
    apply div_neg_of_neg_of_pos _ hs2
    simp only [Nk] at hN; linarith

lemma fk_pos (hκ : 1 < κ) {x : ℝ} (hx0 : 0 < x) (hx : x < π / κ) : 0 < fk κ x := by
  obtain ⟨h1, h2⟩ := sin_pos_of_lt hκ hx0 hx
  exact div_pos h1 h2

lemma fk_end (hκ : 1 < κ) : fk κ (π / κ) = 0 := by
  have hk0 : κ ≠ 0 := by positivity
  simp [fk, mul_div_cancel₀ π hk0]

/-- Near `0`, `f_κ(x) > κ − κ³x²/6`. -/
lemma fk_lower (hκ : 1 < κ) {x : ℝ} (hx0 : 0 < x) (hx : x < π / κ) :
    κ - κ ^ 3 * x ^ 2 / 6 < fk κ x := by
  obtain ⟨h1, h2⟩ := sin_pos_of_lt hκ hx0 hx
  have hk0 : 0 < κ := by linarith
  have hlow := Real.sin_gt_sub_cube (show 0 < κ * x by positivity)
  have hup := Real.sin_lt hx0
  rw [fk, lt_div_iff₀ h2]
  -- (κ − κ³x²/6) sin x < sin κx ; split on the sign of the left factor
  rcases le_or_gt (κ - κ ^ 3 * x ^ 2 / 6) 0 with hneg | hpos
  · nlinarith
  · calc (κ - κ ^ 3 * x ^ 2 / 6) * Real.sin x ≤ (κ - κ ^ 3 * x ^ 2 / 6) * x :=
          mul_le_mul_of_nonneg_left hup.le hpos.le
      _ = κ * x - (κ * x) ^ 3 / 6 := by ring
      _ < Real.sin (κ * x) := hlow

/-- **Range**: every `y ∈ (0, κ)` is attained by `f_κ` on `(0, π/κ)`. -/
theorem fk_surj (hκ : 1 < κ) {y : ℝ} (hy0 : 0 < y) (hyκ : y < κ) :
    ∃ x ∈ Ioo 0 (π / κ), fk κ x = y := by
  have hk0 : 0 < κ := by linarith
  set δ := min 1 (1 - y / κ) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by rw [sub_pos, div_lt_one hk0]; exact hyκ)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ 1 - y / κ := min_le_right _ _
  set x0 := δ / κ
  have hx0 : 0 < x0 := by positivity
  have hx0π : x0 < π / κ := div_lt_div_of_pos_right (by linarith [Real.two_le_pi]) hk0
  have hf0 : y < fk κ x0 := by
    refine lt_of_le_of_lt ?_ (fk_lower hκ hx0 hx0π)
    have e : κ ^ 3 * x0 ^ 2 / 6 = κ * δ ^ 2 / 6 := by simp only [x0]; field_simp
    rw [e]
    have hyk : y = κ * (y / κ) := by field_simp
    have : δ ^ 2 ≤ δ := by nlinarith
    nlinarith
  have hcont : ContinuousOn (fk κ) (Icc x0 (π / κ)) := by
    intro z hz
    have hz0 : 0 < z := lt_of_lt_of_le hx0 hz.1
    have hzπ : z < π := lt_of_le_of_lt hz.2 (div_lt_self Real.pi_pos hκ)
    have : Real.sin z ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hz0 hzπ).ne'
    apply ContinuousAt.continuousWithinAt
    exact ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousAt).div
      Real.continuous_sin.continuousAt this
  obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc' hx0π.le hcont
    ⟨by rw [fk_end hκ]; exact hy0.le, hf0.le⟩
  refine ⟨x, ⟨lt_of_lt_of_le hx0 hx.1, lt_of_le_of_ne hx.2 ?_⟩, hfx⟩
  rintro rfl; rw [fk_end hκ] at hfx; linarith

/-! ## The two-shell theorem -/

/-- Paper (ratio): `g(R) = [sin(d₂/R)/sin(d₁/R)]^L`. -/
noncomputable def gR (d₁ d₂ : ℝ) (L : ℕ) (R : ℝ) : ℝ := (Real.sin (d₂ / R) / Real.sin (d₁ / R)) ^ L

lemma gR_eq_fk {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (L : ℕ) (R : ℝ) :
    gR d₁ d₂ L R = fk (d₂ / d₁) (d₁ / R) ^ L := by
  rw [gR, fk]; congr 3; field_simp

/-- **Uniqueness of the radius**: for `0 < d₁ < d₂`, `κ = d₂/d₁`, `L ≥ 1` and every measured ratio
`g` with `0 < g^{1/L} < κ` (i.e. `0 < g < κ^L`), there is exactly one `R > d₂/π` with `g(R) = g`. -/
theorem radius_existsUnique {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd : d₁ < d₂) {L : ℕ} (hL : 1 ≤ L)
    {g : ℝ} (hg0 : 0 < g) (hgκ : g < (d₂ / d₁) ^ L) :
    ∃! R, d₂ / π < R ∧ gR d₁ d₂ L R = g := by
  set κ := d₂ / d₁ with hκdef
  have hκ : 1 < κ := by rw [hκdef, one_lt_div hd₁]; exact hd
  have hk0 : 0 < κ := by linarith
  have hL0 : L ≠ 0 := by omega
  -- R ↦ x = d₁/R maps (d₂/π, ∞) onto (0, π/κ)
  have hd2 : 0 < d₂ := by linarith
  have hxR : ∀ R, d₂ / π < R → 0 < d₁ / R ∧ d₁ / R < π / κ := by
    intro R hR
    have hR0 : 0 < R := lt_trans (div_pos hd2 Real.pi_pos) hR
    refine ⟨div_pos hd₁ hR0, ?_⟩
    rw [hκdef, div_div_eq_mul_div, div_lt_div_iff₀ hR0 (by linarith), mul_comm]
    have := (div_lt_iff₀ Real.pi_pos).mp hR
    nlinarith
  set y := g ^ ((L : ℝ)⁻¹) with hy
  have hyL : y ^ L = g := Real.rpow_inv_natCast_pow hg0.le hL0
  have hy0 : 0 < y := Real.rpow_pos_of_pos hg0 _
  have hyκ : y < κ := by
    by_contra h; push Not at h
    have := pow_le_pow_left₀ hk0.le h L
    linarith
  obtain ⟨x, hx, hfx⟩ := fk_surj hκ hy0 hyκ
  have hx2 : x * d₂ < π * d₁ := by
    have h := hx.2
    rw [hκdef, div_div_eq_mul_div, lt_div_iff₀ hd2] at h
    exact h
  refine ⟨d₁ / x, ⟨?_, ?_⟩, ?_⟩
  · rw [div_lt_div_iff₀ Real.pi_pos hx.1]; linarith
  · rw [gR_eq_fk hd₁, div_div_cancel₀ hd₁.ne', hfx, hyL]
  · rintro R ⟨hR, hgR⟩
    obtain ⟨hxR0, hxR1⟩ := hxR R hR
    rw [gR_eq_fk hd₁, ← hyL, ← hfx] at hgR
    have heq : fk κ (d₁ / R) = fk κ x :=
      (pow_left_inj₀ (fk_pos hκ hxR0 hxR1).le (fk_pos hκ hx.1 hx.2).le hL0).mp hgR
    have hinj := (fk_strictAnti hκ).injOn ⟨hxR0, hxR1.le⟩ ⟨hx.1, hx.2.le⟩ heq
    have hR0 : 0 < R := lt_trans (div_pos hd2 Real.pi_pos) hR
    rw [← hinj, div_div_cancel₀ hd₁.ne']

/-- **Thm (Conditional two-shell curvature reconstruction), FBS3R-W083#1 part 2.**
Top angular sector `ℓ = L` of the complete band: on shell `j` (geodesic radius `d_j`, true radius
`R₀`) the `2L+1` measured coefficients are `b_j = a · sin^L(d_j/R₀) · x` with an unknown
realisation vector `x ≠ 0` and an unknown nonzero amplitude `a` (`a = a_{LL}` times any band-power
scale).  Then `b₂ = g(R₀) b₁`, the measured ratio `g = ⟨b₁,b₂⟩/‖b₁‖²` equals `g(R₀)`, and `R₀` is the
**unique** radius `R > d₂/π` with `g(R) = g` — determined from `(b₁, b₂)` alone, without `x` or `a`. -/
theorem two_shell_reconstruction {d₁ d₂ R₀ : ℝ} (hd₁ : 0 < d₁) (hd : d₁ < d₂) (hR₀ : d₂ / π < R₀)
    {L n : ℕ} (hL : 1 ≤ L) (a : ℝ) (ha : a ≠ 0) (x : Fin n → ℝ) (hx : x ≠ 0) :
    let b₁ := (a * Real.sin (d₁ / R₀) ^ L) • x
    let b₂ := (a * Real.sin (d₂ / R₀) ^ L) • x
    b₂ = gR d₁ d₂ L R₀ • b₁ ∧
    dotProduct b₁ b₂ / dotProduct b₁ b₁ = gR d₁ d₂ L R₀ ∧
    ∃! R, d₂ / π < R ∧ gR d₁ d₂ L R = dotProduct b₁ b₂ / dotProduct b₁ b₁ := by
  intro b₁ b₂
  set κ := d₂ / d₁ with hκdef
  have hκ : 1 < κ := by rw [hκdef, one_lt_div hd₁]; exact hd
  have hk0 : 0 < κ := by linarith
  have hd2 : 0 < d₂ := by linarith
  have hL0 : L ≠ 0 := by omega
  have hR0 : 0 < R₀ := lt_trans (div_pos hd2 Real.pi_pos) hR₀
  have hxR : ∀ R, d₂ / π < R → 0 < d₁ / R ∧ d₁ / R < π / κ := by
    intro R hR
    have hR0 : 0 < R := lt_trans (div_pos hd2 Real.pi_pos) hR
    refine ⟨div_pos hd₁ hR0, ?_⟩
    rw [hκdef, div_div_eq_mul_div, div_lt_div_iff₀ hR0 (by linarith), mul_comm]
    have := (div_lt_iff₀ Real.pi_pos).mp hR
    nlinarith
  obtain ⟨hx0, hx1⟩ := hxR R₀ hR₀
  obtain ⟨-, hs1⟩ := sin_pos_of_lt hκ hx0 hx1
  have hb : b₂ = gR d₁ d₂ L R₀ • b₁ := by
    simp only [b₁, b₂, gR, smul_smul]
    congr 1
    rw [div_pow, div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hs1.ne')]; ring
  have hxx : dotProduct x x ≠ 0 := by
    intro h; exact hx (dotProduct_self_eq_zero.mp h)
  have hb1 : dotProduct b₁ b₁ ≠ 0 := by
    simp only [b₁, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    have : a * Real.sin (d₁ / R₀) ^ L ≠ 0 := mul_ne_zero ha (pow_ne_zero _ hs1.ne')
    exact mul_ne_zero this (mul_ne_zero this hxx)
  have hg : dotProduct b₁ b₂ / dotProduct b₁ b₁ = gR d₁ d₂ L R₀ := by
    rw [hb, dotProduct_smul, smul_eq_mul, mul_div_assoc, div_self hb1, mul_one]
  refine ⟨hb, hg, ?_⟩
  rw [hg]
  refine ⟨R₀, ⟨hR₀, rfl⟩, ?_⟩
  rintro R ⟨hR, hgR⟩
  obtain ⟨hxR0, hxR1⟩ := hxR R hR
  rw [gR_eq_fk hd₁, gR_eq_fk hd₁] at hgR
  have heq : fk κ (d₁ / R) = fk κ (d₁ / R₀) :=
    (pow_left_inj₀ (fk_pos hκ hxR0 hxR1).le (fk_pos hκ hx0 hx1).le hL0).mp hgR
  have hinj := (fk_strictAnti hκ).injOn ⟨hxR0, hxR1.le⟩ ⟨hx0, hx1.le⟩ heq
  have hR0' : 0 < R := lt_trans (div_pos hd2 Real.pi_pos) hR
  calc R = d₁ / (d₁ / R) := (div_div_cancel₀ hd₁.ne').symm
    _ = d₁ / (d₁ / R₀) := by rw [hinj]
    _ = R₀ := div_div_cancel₀ hd₁.ne'

/-- **Closed form for `κ = 2`** (paper (closedform)): if `d₂ = 2d₁` and `R > d₂/π`, then
`R = d₁ / arccos(g^{1/L}/2)` with `g = g(R)`. -/
theorem closed_form_kappa_two {d₁ R : ℝ} (hd₁ : 0 < d₁) (hR : 2 * d₁ / π < R) {L : ℕ} (hL : 1 ≤ L) :
    R = d₁ / Real.arccos (gR d₁ (2 * d₁) L R ^ ((L : ℝ)⁻¹) / 2) := by
  have hR0 : 0 < R := lt_trans (div_pos (by positivity) Real.pi_pos) hR
  have hx0 : 0 < d₁ / R := div_pos hd₁ hR0
  have hx1 : d₁ / R < π / 2 := by
    rw [div_lt_div_iff₀ hR0 two_pos]
    have := (div_lt_iff₀ Real.pi_pos).mp hR
    linarith
  have hs : Real.sin (d₁ / R) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith [Real.pi_pos])).ne'
  have hc : 0 < Real.cos (d₁ / R) := Real.cos_pos_of_mem_Ioo ⟨by linarith, hx1⟩
  have hg : gR d₁ (2 * d₁) L R = (2 * Real.cos (d₁ / R)) ^ L := by
    rw [gR, show 2 * d₁ / R = 2 * (d₁ / R) by ring, Real.sin_two_mul]
    congr 1; field_simp
  rw [hg, Real.pow_rpow_inv_natCast (by positivity) (by omega),
    mul_div_cancel_left₀ _ two_ne_zero, Real.arccos_cos hx0.le (by linarith [Real.pi_pos]),
    div_div_cancel₀ hd₁.ne']

/-! ## Thin layer: injectivity of `A_ε` -/

/-- Radial profile of one angular sector observed at `θ = χ₀ + εs`:
`(sin θ)^ℓ p(cos θ)` (paper eq. (poly)). -/
noncomputable def prof (χ₀ ε : ℝ) (ℓ : ℕ) (p : Polynomial ℝ) (s : ℝ) : ℝ :=
  Real.sin (χ₀ + ε * s) ^ ℓ * p.eval (Real.cos (χ₀ + ε * s))

lemma prof_continuous (χ₀ ε : ℝ) (ℓ : ℕ) (p : Polynomial ℝ) : Continuous (prof χ₀ ε ℓ p) := by
  unfold prof
  have h1 : Continuous fun s : ℝ => χ₀ + ε * s := by fun_prop
  exact ((Real.continuous_sin.comp h1).pow ℓ).mul ((Polynomial.continuous p).comp
    (Real.continuous_cos.comp h1))

/-- Layer norm of one sector, paper (layernorm): `∫_{-1}^{1} w(s) |(sin θ)^ℓ p(cos θ)|² ds`. -/
noncomputable def layerNormSq (w : ℝ → ℝ) (χ₀ ε : ℝ) (ℓ : ℕ) (p : Polynomial ℝ) : ℝ :=
  ∫ s in (-1:ℝ)..1, w s * prof χ₀ ε ℓ p s ^ 2

/-- **Injectivity of `A_ε`, one sector.**  For `0 < ε < min(χ₀, π − χ₀)` and any integrable
weight `w ≥ 0` that is positive a.e. on some interval `(a,b) ⊆ [-1,1]`: if the layer norm of
the sector profile vanishes, the sector polynomial is `0`. -/
theorem layer_injective_sector {χ₀ ε : ℝ} (hε : 0 < ε) (hε₁ : ε < χ₀) (hε₂ : ε < π - χ₀)
    {w : ℝ → ℝ} (hw0 : ∀ s, 0 ≤ w s) (hwi : IntervalIntegrable w MeasureTheory.volume (-1) 1)
    {a b : ℝ} (ha : -1 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hwpos : ∀ᵐ s ∂(MeasureTheory.volume.restrict (Ioo a b)), 0 < w s)
    (ℓ : ℕ) (p : Polynomial ℝ) (h : layerNormSq w χ₀ ε ℓ p = 0) : p = 0 := by
  have hcont := prof_continuous χ₀ ε ℓ p
  have hint : IntervalIntegrable (fun s => w s * prof χ₀ ε ℓ p s ^ 2) MeasureTheory.volume (-1) 1 :=
    hwi.mul_continuousOn (hcont.pow 2).continuousOn
  have hae := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae (by norm_num)
    (Filter.Eventually.of_forall fun s => mul_nonneg (hw0 s) (sq_nonneg _)) hint).mp h
  have hsub : Ioo a b ⊆ Ioc (-1) 1 := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hae' := MeasureTheory.ae_restrict_of_ae_restrict_of_subset hsub hae
  have hg : ∀ᵐ s ∂(MeasureTheory.volume.restrict (Ioo a b)), prof χ₀ ε ℓ p s = 0 := by
    filter_upwards [hae', hwpos] with s h1 h2
    have : w s * prof χ₀ ε ℓ p s ^ 2 = 0 := h1
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact pow_eq_zero_iff (by norm_num) |>.mp h
  -- continuity: the profile vanishes everywhere on `(a,b)`
  have hzero : ∀ s ∈ Ioo a b, prof χ₀ ε ℓ p s = 0 := by
    by_contra hne
    push Not at hne
    obtain ⟨s₀, hs₀, hne⟩ := hne
    set U := Ioo a b ∩ {s | prof χ₀ ε ℓ p s ≠ 0}
    have hU : IsOpen U := isOpen_Ioo.inter (isOpen_ne_fun hcont continuous_const)
    have hpos : 0 < MeasureTheory.volume U := hU.measure_pos _ ⟨s₀, hs₀, hne⟩
    have h0 : MeasureTheory.volume.restrict (Ioo a b) {s | ¬ prof χ₀ ε ℓ p s = 0} = 0 :=
      MeasureTheory.ae_iff.mp hg
    rw [MeasureTheory.Measure.restrict_apply' measurableSet_Ioo] at h0
    have : U = {s | ¬ prof χ₀ ε ℓ p s = 0} ∩ Ioo a b := by
      ext s; simp [U, and_comm]
    rw [this, h0] at hpos
    exact lt_irrefl _ hpos
  -- θ = χ₀ + εs ∈ (0, π) for s ∈ [-1, 1]
  have hθ : ∀ s ∈ Ioo a b, χ₀ + ε * s ∈ Icc 0 π ∧ Real.sin (χ₀ + ε * s) ≠ 0 := by
    intro s hs
    have h1 : -1 < s := by linarith [hs.1]
    have h2 : s < 1 := by linarith [hs.2]
    have l1 : 0 < χ₀ + ε * s := by nlinarith
    have l2 : χ₀ + ε * s < π := by nlinarith
    exact ⟨⟨l1.le, l2.le⟩, (Real.sin_pos_of_pos_of_lt_pi l1 l2).ne'⟩
  apply Polynomial.eq_zero_of_infinite_isRoot
  have hinj : InjOn (fun s => Real.cos (χ₀ + ε * s)) (Ioo a b) := by
    intro s hs t ht hst
    have := Real.injOn_cos (hθ s hs).1 (hθ t ht).1 hst
    have : ε * s = ε * t := by linarith
    exact mul_left_cancel₀ hε.ne' this
  refine ((Set.Ioo_infinite hab).image hinj).mono ?_
  rintro _ ⟨s, hs, rfl⟩
  have := hzero s hs
  simp only [prof] at this
  exact (mul_eq_zero.mp this).resolve_left (pow_ne_zero _ (hθ s hs).2)

/-- **Injectivity of `A_ε` on the full band** (sum over angular sectors; by orthonormality of
`Y_{ℓm}` in `L²(S², dσ)` — model input — the layer norm of `u = Σ (sin θ)^ℓ p_{ℓm}(cos θ) Y_{ℓm}`
is the sum of the sector layer norms). -/
theorem layer_injective {ι : Type*} (S : Finset ι) (ℓ : ι → ℕ) (p : ι → Polynomial ℝ)
    {χ₀ ε : ℝ} (hε : 0 < ε) (hε₁ : ε < χ₀) (hε₂ : ε < π - χ₀)
    {w : ℝ → ℝ} (hw0 : ∀ s, 0 ≤ w s) (hwi : IntervalIntegrable w MeasureTheory.volume (-1) 1)
    {a b : ℝ} (ha : -1 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hwpos : ∀ᵐ s ∂(MeasureTheory.volume.restrict (Ioo a b)), 0 < w s)
    (h : ∑ i ∈ S, layerNormSq w χ₀ ε (ℓ i) (p i) = 0) : ∀ i ∈ S, p i = 0 := by
  have hnn : ∀ i ∈ S, 0 ≤ layerNormSq w χ₀ ε (ℓ i) (p i) := fun i _ =>
    intervalIntegral.integral_nonneg (by norm_num) fun s _ => mul_nonneg (hw0 s) (sq_nonneg _)
  intro i hi
  exact layer_injective_sector hε hε₁ hε₂ hw0 hwi ha hab hb hwpos (ℓ i) (p i)
    ((Finset.sum_eq_zero_iff_of_nonneg hnn).mp h i hi)

/-- **Upper half of the scaling law `λ_{ℓk}(ε) = O(ε^{2k})`**: in sector `ℓ` the radial profile
`(sin θ)^ℓ (cos θ − cos χ₀)^k` (a fixed field, `ε`-independent full-space norm) has layer norm
`≤ ε^{2k} ∫ w`.  (The matching lower bound `Ω(ε^{2k})` and the exact weakest-branch coefficient
are **not** formalised.) -/
theorem layer_upper (w : ℝ → ℝ) (hw0 : ∀ s, 0 ≤ w s)
    (hwi : IntervalIntegrable w MeasureTheory.volume (-1) 1) (χ₀ : ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (ℓ k : ℕ) :
    layerNormSq w χ₀ ε ℓ ((Polynomial.X - Polynomial.C (Real.cos χ₀)) ^ k) ≤
      ε ^ (2 * k) * ∫ s in (-1:ℝ)..1, w s := by
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on (by norm_num)
  · exact hwi.mul_continuousOn ((prof_continuous _ _ _ _).pow 2).continuousOn
  · exact hwi.const_mul _
  intro s hs
  have hs1 : |s| ≤ 1 := abs_le.mpr ⟨hs.1, hs.2⟩
  simp only [prof, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  have hd : (Real.cos (χ₀ + ε * s) - Real.cos χ₀) ^ 2 ≤ ε ^ 2 := by
    have h := Real.abs_cos_sub_cos_le (χ₀ + ε * s) χ₀
    rw [show χ₀ + ε * s - χ₀ = ε * s by ring, abs_mul, abs_of_nonneg hε] at h
    have h' : |Real.cos (χ₀ + ε * s) - Real.cos χ₀| ≤ ε := by nlinarith [abs_nonneg s]
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h' 2
  have hsn : (Real.sin (χ₀ + ε * s) ^ 2) ≤ 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (χ₀ + ε * s), sq_nonneg (Real.cos (χ₀ + ε * s))]
  have e : (Real.sin (χ₀ + ε * s) ^ ℓ * (Real.cos (χ₀ + ε * s) - Real.cos χ₀) ^ k) ^ 2 =
      (Real.sin (χ₀ + ε * s) ^ 2) ^ ℓ * ((Real.cos (χ₀ + ε * s) - Real.cos χ₀) ^ 2) ^ k := by
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm ℓ 2, mul_comm k 2]
  rw [e]
  have h1 : (Real.sin (χ₀ + ε * s) ^ 2) ^ ℓ ≤ 1 := pow_le_one₀ (sq_nonneg _) hsn
  have h2 : ((Real.cos (χ₀ + ε * s) - Real.cos χ₀) ^ 2) ^ k ≤ ε ^ (2 * k) := by
    rw [pow_mul]; exact pow_le_pow_left₀ (sq_nonneg _) hd k
  have h3 : (Real.sin (χ₀ + ε * s) ^ 2) ^ ℓ * ((Real.cos (χ₀ + ε * s) - Real.cos χ₀) ^ 2) ^ k
      ≤ ε ^ (2 * k) := by
    calc _ ≤ 1 * ε ^ (2 * k) := mul_le_mul h1 h2 (by positivity) zero_le_one
      _ = _ := one_mul _
  calc w s * _ ≤ w s * ε ^ (2 * k) := mul_le_mul_of_nonneg_left h3 (hw0 s)
    _ = ε ^ (2 * k) * w s := mul_comm _ _

/-- Multiplicity of the scaling power `ε^{2k}` in the complete thin-layer spectrum:
`Σ_{ℓ=0}^{L−k} (2ℓ+1) = (L−k+1)²` (sector `ℓ` contributes `2ℓ+1` copies of each `k ≤ L−ℓ`). -/
theorem thin_multiplicity (L k : ℕ) :
    ∑ ℓ ∈ Finset.range (L - k + 1), (2 * ℓ + 1) = (L - k + 1) ^ 2 := by
  generalize L - k = n
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

end APEX.Archive.W083c

