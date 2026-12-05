import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Tactic.Linarith

/-!
# Geometric core of the "circles in the sky" test of cosmic topology (APEX-COS-5)

**Status: KNOWN_RESULT (Cornish–Spergel–Starkman 1998), the elementary geometric layer formalized
here.** In a multiply connected universe `X/Γ` (here `X` any metric space, in practice `ℝ³`, `S³`
or `H³`), the last-scattering sphere `S = sphere o R` around the observer `o` and its image under a
deck transformation `g ∈ Γ` can intersect; each intersection is seen twice in the CMB, as a pair of
circles with matched temperature patterns.

## Main results
* `image_sphere_eq`: `g '' S = sphere (g o) R` for an isometry `g`.
* `matched_pair`: `g` maps `S ∩ g⁻¹(S)` bijectively onto `g(S) ∩ S` — circles come in pairs.
* `no_circles_of_far`: if `dist o (g o) > 2R` then `S ∩ g(S) = ∅` (no matched circles).
* `inner_plane` (Euclidean case): `x ∈ S ∩ (S + v) ↔ ‖x‖ = R ∧ 2⟪x, v⟫ = ‖v‖²` — the
  intersection lies in the bisecting plane; `circle_radius`: `‖x − v/2‖² = R² − ‖v‖²/4`.

Logic of the observational test: **absence** of matched circles (Planck 2015/2018 searches)
implies `dist(o, g o) > 2R_LSS` for every `g` that the search would detect, i.e. only lower bounds
on the size of the fundamental domain. These lemmas prove the geometric implications only; no
statement about actual CMB data is formalized, and no topology of the Universe is "proved".
-/

namespace APEX.Cosmology.MatchedCircles

open Metric Set

section Metric
variable {X : Type*} [MetricSpace X]

theorem image_sphere_eq (g : X ≃ᵢ X) (o : X) (R : ℝ) : g '' sphere o R = sphere (g o) R :=
  g.image_sphere o R

/-- Matched pair: the circle `S ∩ g⁻¹(S)` is carried by `g` onto the circle `g(S) ∩ S`. -/
theorem matched_pair (g : X ≃ᵢ X) (o : X) (R : ℝ) :
    g '' (sphere o R ∩ g ⁻¹' sphere o R) = g '' sphere o R ∩ sphere o R := by
  rw [Set.image_inter g.injective, Set.image_preimage_eq _ g.surjective]

/-- Necessary condition for circles: the observer and its image are at most `2R` apart. -/
theorem dist_le_of_circle (g : X ≃ᵢ X) (o : X) (R : ℝ)
    (h : (sphere o R ∩ g '' sphere o R).Nonempty) : dist o (g o) ≤ 2 * R := by
  obtain ⟨x, hx1, hx2⟩ := h
  rw [image_sphere_eq] at hx2
  rw [mem_sphere] at hx1 hx2
  calc dist o (g o) ≤ dist o x + dist x (g o) := dist_triangle _ _ _
    _ = 2 * R := by rw [dist_comm, hx1, hx2]; ring

/-- **No circles.** If every non-trivial deck transformation moves the observer more than `2R`,
the last-scattering sphere meets none of its images. -/
theorem no_circles_of_far (g : X ≃ᵢ X) (o : X) (R : ℝ) (h : 2 * R < dist o (g o)) :
    sphere o R ∩ g '' sphere o R = ∅ := by
  by_contra hne
  have := dist_le_of_circle g o R (Set.nonempty_iff_ne_empty.mpr hne)
  linarith

end Metric

section Euclid
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open RealInnerProductSpace

/-- For a translation by `v`: `x` lies on both spheres iff it lies on `S` and on the bisecting plane. -/
theorem inner_plane (x v : E) (R : ℝ) :
    (‖x‖ = R ∧ ‖x - v‖ = R) ↔ (‖x‖ = R ∧ 2 * ⟪x, v⟫ = ‖v‖ ^ 2) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have := norm_sub_sq_real x v
    rw [h1, h2] at this
    linarith
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have h3 := norm_sub_sq_real x v
    rw [h1] at h3
    have h4 : ‖x - v‖ ^ 2 = R ^ 2 := by linarith
    have hR : 0 ≤ R := h1 ▸ norm_nonneg x
    exact (pow_left_inj₀ (norm_nonneg _) hR two_ne_zero).mp h4

/-- The matched circle has centre `v/2` and radius `√(R² − ‖v‖²/4)`. -/
theorem circle_radius (x v : E) (R : ℝ) (h1 : ‖x‖ = R) (h2 : ‖x - v‖ = R) :
    ‖x - (1 / 2 : ℝ) • v‖ ^ 2 = R ^ 2 - ‖v‖ ^ 2 / 4 := by
  have hp := ((inner_plane x v R).mp ⟨h1, h2⟩).2
  rw [norm_sub_sq_real, norm_smul, inner_smul_right, h1]
  have : ‖(1 / 2 : ℝ)‖ = 1 / 2 := by norm_num
  rw [this]
  nlinarith

end Euclid

end APEX.Cosmology.MatchedCircles
