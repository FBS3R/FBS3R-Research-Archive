import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Regular
import APEX.S3.Sphere

/-!
# Completeness of spherical harmonics on `S³` (uniform and `L²` density)

`Sph = Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1`, the round unit 3-sphere in `ℝ⁴`.
`res : ℝ[x₀,…,x₃] →ₐ C(S³, ℝ)` is restriction of polynomial functions (`aeval` at the coordinate
functions).  `HH ℝ n` (from `APEX.S3.Sphere`) is the space of harmonic homogeneous polynomials of
degree `n`, `dim = (n+1)²`; `harm n = res(HH ℝ n)` is the space of degree-`n` spherical harmonics
and `Harm = ⨆ n, harm n` their (algebraic) span.

## Proved (no `sorry`)
* `res_range_le_Harm`: every polynomial restricted to `S³` is a finite sum of spherical harmonics
  (iterated Fischer decomposition `P_{n+2} = H_{n+2} ⊕ |x|²·P_n` and `|x|² = 1` on `S³`).
* `res_injOn_HH`: restriction is injective on each `HH ℝ n` (a homogeneous polynomial vanishing on
  `S³` vanishes identically), hence `finrank_harm : dim harm n = (n+1)²`.
* `Harm_dense`: **the span of spherical harmonics is dense in `C(S³, ℝ)`** (sup norm), by
  Stone–Weierstrass.
* `Harm_dense_Lp`: for **every finite Borel measure** `μ` on `S³` (in particular the round
  surface measure) and every `1 ≤ p < ∞`, the image of `Harm` in `Lᵖ(S³, μ)` is dense; for `p = 2`
  (`Harm_dense_L2`) this is the completeness of spherical harmonics in `L²(S³)`.

## Not proved
* Orthogonality in `L²(S³, σ)` of harmonics of different degrees: Mathlib (this version, built
  part) has no surface measure on spheres (`HaarToSphere` is unbuilt) and no Green identity on
  `S³`, so the Hilbert direct sum `L²(S³) = ⨁ₙ Hₙ` is reached only as "dense span", not as an
  orthogonal decomposition.
-/

namespace APEX.S3.Density

open MvPolynomial APEX.S3.Sphere

/-! ## Local copy of `MvPolynomial.funext` (its module is unbuilt here) -/

section Funext
variable {R : Type*} [CommRing R]

theorem polynomial_eval_eval₂' {S σ : Type*} [CommSemiring S]
    {x : S} (f : R →+* Polynomial S) (g : σ → Polynomial S) (p : MvPolynomial σ R) :
    Polynomial.eval x (eval₂ f g p) =
      eval₂ ((Polynomial.evalRingHom x).comp f) (fun s => Polynomial.eval x (g s)) p := by
  apply induction_on p
  · simp
  · intro p q hp hq
    simp [hp, hq]
  · intro p n hp
    simp [hp]

theorem eval_polynomial_eval_finSuccEquiv' {n : ℕ} {x : Fin n → R}
    (f : MvPolynomial (Fin (n + 1)) R) (q : MvPolynomial (Fin n) R) :
    (eval x) (Polynomial.eval q (finSuccEquiv R n f)) = eval (Fin.cases (eval x q) x) f := by
  simp only [finSuccEquiv_apply, coe_eval₂Hom, polynomial_eval_eval₂', eval_eval₂]
  conv in RingHom.comp _ _ =>
    refine @RingHom.ext _ _ _ _ _ (RingHom.id _) fun r => ?_
    simp
  simp only [eval₂_id]
  congr
  funext i
  refine Fin.cases (by simp) (by simp) i

theorem eq_zero_of_eval_eq_zero [IsDomain R] [Infinite R] {n : ℕ} {p : MvPolynomial (Fin n) R}
    (h : ∀ x, eval x p = 0) : p = 0 := by
  induction n with
  | zero =>
    have h0 := h finZeroElim
    rw [eq_C_of_isEmpty p, eval_C] at h0
    rw [eq_C_of_isEmpty p, h0, map_zero]
  | succ n ih =>
    apply (finSuccEquiv R n).injective
    rw [map_zero]
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.infinite_univ.image (C_injective (Fin n) R).injOn).mono
    rintro _ ⟨r, -, rfl⟩
    refine ih fun x => ?_
    rw [eval_polynomial_eval_finSuccEquiv']
    exact h _

end Funext

/-! ## The sphere and restriction of polynomials -/

/-- The round unit sphere `S³ ⊂ ℝ⁴`. -/
noncomputable abbrev Sph := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- Borel σ-algebra on `S³`. -/
instance : MeasurableSpace Sph := borel Sph
instance : BorelSpace Sph := ⟨rfl⟩

/-- Coordinate functions on `S³`. -/
def coord (i : Fin 4) : C(Sph, ℝ) :=
  ⟨fun x => (x : EuclideanSpace ℝ (Fin 4)) i, by fun_prop⟩

/-- Restriction of polynomial functions on `ℝ⁴` to `S³`. -/
noncomputable def res : MvPolynomial (Fin 4) ℝ →ₐ[ℝ] C(Sph, ℝ) := aeval coord

lemma res_apply (p : MvPolynomial (Fin 4) ℝ) (x : Sph) :
    res p x = eval (fun i => (x : EuclideanSpace ℝ (Fin 4)) i) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [res]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i h =>
    rw [map_mul, ContinuousMap.mul_apply, h, map_mul, eval_X]
    simp [res, coord]

lemma res_qq : res (qq ℝ) = 1 := by
  ext x
  rw [res_apply]
  have hx : ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1 := by simp
  have h2 := EuclideanSpace.norm_eq (x : EuclideanSpace ℝ (Fin 4))
  rw [hx] at h2
  have h3 : ∑ i, ‖(x : EuclideanSpace ℝ (Fin 4)) i‖ ^ 2 = 1 := by
    have := congrArg (· ^ 2) h2
    simp only [one_pow] at this
    rw [this, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp only [qq, map_sum, map_pow, eval_X, ContinuousMap.one_apply]
  simpa [Real.norm_eq_abs, sq_abs] using h3

/-- Degree-`n` spherical harmonics on `S³`. -/
noncomputable def harm (n : ℕ) : Submodule ℝ C(Sph, ℝ) := (HH ℝ n).map res.toLinearMap

/-- The span of all spherical harmonics. -/
noncomputable def Harm : Submodule ℝ C(Sph, ℝ) := ⨆ n, harm n

lemma harm_le (n : ℕ) : harm n ≤ Harm := le_iSup harm n

lemma res_mem_of_mem_PP : ∀ n : ℕ, ∀ f ∈ PP ℝ n, res f ∈ Harm := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro f hf
    match n, ih, hf with
    | 0, _, hf =>
      exact harm_le 0 ⟨f, ⟨hf, lap_eq_zero_of_lt hf (by norm_num)⟩, rfl⟩
    | 1, _, hf =>
      exact harm_le 1 ⟨f, ⟨hf, lap_eq_zero_of_lt hf (by norm_num)⟩, rfl⟩
    | m + 2, ih, hf =>
      obtain ⟨⟨h, g⟩, ⟨hh, hg, rfl⟩, -⟩ := fischer_real m hf
      rw [map_add, map_mul, res_qq, one_mul]
      exact Submodule.add_mem _ (harm_le (m + 2) ⟨h, hh, rfl⟩) (ih m (by omega) g hg)

/-- Every polynomial restricted to `S³` is a finite sum of spherical harmonics. -/
theorem res_range_le_Harm (p : MvPolynomial (Fin 4) ℝ) : res p ∈ Harm := by
  rw [← sum_homogeneousComponent p, map_sum]
  exact Submodule.sum_mem _ fun n _ =>
    res_mem_of_mem_PP n _ (homogeneousComponent_mem n p)

/-- A homogeneous polynomial vanishing on `S³` is zero. -/
theorem eq_zero_of_res {n : ℕ} {h : MvPolynomial (Fin 4) ℝ} (hh : h.IsHomogeneous n)
    (h0 : res h = 0) : h = 0 := by
  apply eq_zero_of_eval_eq_zero
  have hS : ∀ y : EuclideanSpace ℝ (Fin 4), ‖y‖ = 1 → eval (fun i => y i) h = 0 := by
    intro y hy
    have := congrArg (fun F : C(Sph, ℝ) => F ⟨y, by simpa using hy⟩) h0
    simpa [res_apply] using this
  intro x
  let y : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 x
  by_cases hy : y = 0
  · -- `x = 0 • e` with `e` a unit vector
    let e : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 1
    have he : ‖e‖ = 1 := by simp [e]
    have hx : x = (0 : ℝ) • (fun i => e i) := by
      funext i
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v i) hy
      simpa [y] using this
    rw [hx, eval_smul_of_isHomogeneous hh, hS e he, mul_zero]
  · have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
    let u : EuclideanSpace ℝ (Fin 4) := ‖y‖⁻¹ • y
    have hu : ‖u‖ = 1 := by
      simp only [u, norm_smul, norm_inv, norm_norm]; exact inv_mul_cancel₀ hn
    have hx : x = ‖y‖ • (fun i => u i) := by
      funext i
      simp only [u, y, Pi.smul_apply, smul_eq_mul, PiLp.smul_apply]
      rw [← mul_assoc, mul_inv_cancel₀ hn, one_mul]
    rw [hx, eval_smul_of_isHomogeneous hh, hS u hu, mul_zero]

/-- Restriction is injective on `HH ℝ n`. -/
theorem res_injOn_HH (n : ℕ) : Function.Injective ((res.toLinearMap).domRestrict (HH ℝ n)) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨h, hh⟩ h0
  have : h = 0 := eq_zero_of_res hh.1 h0
  simp [this]

/-- `dim (degree-n spherical harmonics on S³) = (n+1)²`. -/
theorem finrank_harm (n : ℕ) : Module.finrank ℝ (harm n) = (n + 1) ^ 2 := by
  rw [harm, ← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj (res_injOn_HH n),
    finrank_HH_real]

/-! ## Density -/

lemma separates : (res.range).SeparatesPoints := by
  intro x y hxy
  have : (x : EuclideanSpace ℝ (Fin 4)) ≠ y := fun h => hxy (Subtype.ext h)
  obtain ⟨i, hi⟩ : ∃ i, (x : EuclideanSpace ℝ (Fin 4)) i ≠ (y : EuclideanSpace ℝ (Fin 4)) i := by
    by_contra hc
    push Not at hc
    exact this (PiLp.ext hc)
  exact ⟨coord i, ⟨coord i, ⟨X i, by simp [res]⟩, rfl⟩, hi⟩

/-- **Spherical harmonics are dense in `C(S³, ℝ)`** (uniform norm). -/
theorem Harm_dense : Dense (Harm : Set C(Sph, ℝ)) := by
  have hSW := ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _ separates
  have h1 : closure (res.range : Set C(Sph, ℝ)) = Set.univ := by
    rw [← Subalgebra.topologicalClosure_coe, hSW]; rfl
  rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
  intro f
  have hf : f ∈ closure (res.range : Set C(Sph, ℝ)) := h1 ▸ Set.mem_univ f
  refine closure_mono ?_ hf
  rintro _ ⟨p, rfl⟩
  exact res_range_le_Harm p

open MeasureTheory

/-- **Completeness in `Lᵖ`**: for every finite Borel measure `μ` on `S³` and `1 ≤ p < ∞`,
spherical harmonics are dense in `Lᵖ(S³, μ)`. -/
theorem Harm_dense_Lp (μ : Measure Sph) [IsFiniteMeasure μ] (p : ENNReal) [Fact (1 ≤ p)]
    (hp : p ≠ ⊤) :
    Dense ((ContinuousMap.toLp (E := ℝ) p μ ℝ) '' (Harm : Set C(Sph, ℝ))) :=
  (ContinuousMap.toLp_denseRange ℝ μ ℝ hp).dense_image
    (ContinuousMap.toLp (E := ℝ) p μ ℝ).continuous Harm_dense

/-- `L²` completeness of spherical harmonics on `S³` (any finite Borel measure, e.g. the round
surface measure). -/
theorem Harm_dense_L2 (μ : Measure Sph) [IsFiniteMeasure μ] :
    Dense ((ContinuousMap.toLp (E := ℝ) 2 μ ℝ) '' (Harm : Set C(Sph, ℝ))) :=
  Harm_dense_Lp μ 2 ENNReal.ofNat_ne_top

end APEX.S3.Density

