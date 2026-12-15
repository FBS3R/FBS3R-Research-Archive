import Mathlib.MeasureTheory.Function.L2Space
import APEX.S3.Orthogonality
import APEX.S3.Density

/-!
# The scalar spectrum of the round `S³` (packaged)

`σ` is the round surface measure (Mathlib's `volume.toSphere`, transported to the Borel
σ-algebra used in `APEX.S3.Density`).

**`scalar_spectrum_S3`**: for the spaces `harm k` of degree-`k` spherical harmonics,
1. `dim harm k = (k+1)²`;
2. `harm k ⊥ harm l` in `L²(S³, σ)` for `k ≠ l`;
3. `⨆ₖ harm k` is dense in `L²(S³, σ)`;
4. the spherical Laplacian (Laplacian of the degree-0 extension) acts on `H_k` by `−k(k+2)`.

So `{harm k}` is a complete orthogonal decomposition of `L²(S³)` into eigenspaces of `Δ_{S³}`
with eigenvalues `−k(k+2)` and multiplicities `(k+1)²`.

**`conformal_frequency`**: for the conformally coupled scalar (`−Δ + R_scal/6 = −Δ + 1` on the
unit `S³`) the eigenvalue on `harm k` is `k(k+2) + 1 = (k+1)²`, i.e. frequency `n = k + 1`
with multiplicity `n²` — exactly the mode list used in `FockBekenstein.lean`.
-/

open MeasureTheory MvPolynomial Metric
open APEX.S3.Sphere APEX.S3.Density APEX.S3.Orth

namespace APEX.S3.SpectrumS3

/-- The two σ-algebras on `S³` (subtype of Borel, Borel of subtype) coincide. -/
theorem measurableSpace_eq :
    (Subtype.instMeasurableSpace : MeasurableSpace Sph) = (borel Sph : MeasurableSpace Sph) :=
  @BorelSpace.measurable_eq Sph _ Subtype.instMeasurableSpace (Subtype.borelSpace _)

/-- Transport of a measure along an equality of σ-algebras. -/
def transportMeasure {X : Type*} {m₁ m₂ : MeasurableSpace X} (h : m₁ = m₂)
    (μ : @Measure X m₁) : @Measure X m₂ := h ▸ μ

lemma integral_transport {X : Type*} {m₁ m₂ : MeasurableSpace X} (h : m₁ = m₂)
    (μ : @Measure X m₁) (f : X → ℝ) :
    @integral X ℝ _ _ m₂ (transportMeasure h μ) f = @integral X ℝ _ _ m₁ μ f := by
  subst h; rfl

lemma finite_transport {X : Type*} {m₁ m₂ : MeasurableSpace X} (h : m₁ = m₂)
    (μ : @Measure X m₁) [@IsFiniteMeasure X m₁ μ] :
    @IsFiniteMeasure X m₂ (transportMeasure h μ) := by
  subst h; exact ‹_›

/-- The round surface measure on `S³`, on the Borel σ-algebra of `Density`. -/
noncomputable def sigma : Measure Sph :=
  transportMeasure measurableSpace_eq (volume : Measure V4).toSphere

instance : IsFiniteMeasure sigma := finite_transport measurableSpace_eq _

lemma integral_sigma (f : Sph → ℝ) :
    ∫ u, f u ∂sigma = ∫ u, f u ∂(volume : Measure V4).toSphere :=
  integral_transport measurableSpace_eq _ f

lemma res_eq_ev (p : MvPolynomial (Fin 4) ℝ) (u : Sph) : res p u = ev p (u : V4) := by
  rw [res_apply]; rfl

/-- **Orthogonality** of `harm k` and `harm l` (`k ≠ l`) in `L²(S³, σ)`. -/
theorem harm_orthogonal {k l : ℕ} (hkl : k ≠ l) {f g : C(Sph, ℝ)} (hf : f ∈ harm k)
    (hg : g ∈ harm l) : ∫ u, f u * g u ∂sigma = 0 := by
  obtain ⟨h, hh, rfl⟩ := hf
  obtain ⟨q, hq, rfl⟩ := hg
  rw [integral_sigma]
  simp only [AlgHom.toLinearMap_apply, res_eq_ev]
  exact sphere_orthogonal hkl hh hq

/-- The same, as the `L²` inner product. -/
theorem harm_orthogonal_L2 {k l : ℕ} (hkl : k ≠ l) {f g : C(Sph, ℝ)} (hf : f ∈ harm k)
    (hg : g ∈ harm l) :
    inner ℝ (ContinuousMap.toLp (E := ℝ) 2 sigma ℝ f) (ContinuousMap.toLp (E := ℝ) 2 sigma ℝ g)
      = 0 := by
  rw [ContinuousMap.inner_toLp]
  simp only [RCLike.conj_to_real]
  rw [← harm_orthogonal hkl hf hg]
  congr 1; funext u; ring

/-- **Scalar spectrum of the round `S³`.** -/
theorem scalar_spectrum_S3 :
    (∀ k, Module.finrank ℝ (harm k) = (k + 1) ^ 2) ∧
    (∀ k l, k ≠ l → ∀ f ∈ harm k, ∀ g ∈ harm l, ∫ u, f u * g u ∂sigma = 0) ∧
    Dense ((ContinuousMap.toLp (E := ℝ) 2 sigma ℝ) '' (Harm : Set C(Sph, ℝ))) ∧
    (∀ k, ∀ h ∈ HH ℝ k, ∀ y : E4, Qf y = 1 →
      sphLapF 1 (fun x => eval x h) y = -((k : ℝ) * (k + 2)) * eval y h) :=
  ⟨finrank_harm, fun _ _ hkl _ hf _ hg => harm_orthogonal hkl hf hg, Harm_dense_L2 sigma,
    fun _ _ hh _ hy => sphLapF_one_of_harmonic hh hy⟩

/-- **Conformal scalar.** `k(k+2) + 1 = (k+1)²`: frequency `n = k+1`, multiplicity `n²`. -/
theorem conformal_frequency (k : ℕ) :
    k * (k + 2) + 1 = (k + 1) ^ 2 ∧ Module.finrank ℝ (harm k) = (k + 1) ^ 2 :=
  ⟨by ring, finrank_harm k⟩

end APEX.S3.SpectrumS3
