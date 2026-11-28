import APEX.Anyon.Fibonacci
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Algebra.Group.Subgroup.Lattice

/-!
# Fibonacci anyons: the braid group image is infinite (first step towards universality)

Setting (from `APEX.Anyon.Fibonacci`): on the 2-dimensional fusion space of three `τ`-anyons
(total charge `τ`, basis `1, τ`) the braid generators act by
`σ₁ = R = diag(e^{-4πi/5}, e^{3πi/5}) = diag(-ζ, ζ³)` (`ζ = e^{iπ/5}`) and `σ₂ = F R F`,
`F = !![φ⁻¹, φ^{-1/2}; φ^{-1/2}, -φ⁻¹]`, `F² = 1`. Each generator alone has (projective)
order 10 (`σ₁_pow_scalar_iff`).

## Main results
* `σ₂_inv : σ₂⁻¹ = F σ₁⁻¹ F` (explicit) and `g_eq : g = σ₁ * σ₂⁻¹`.
* `det_g : det g = 1`, `trace_g : tr g = 2 - φ` (`= φ⁻²`).
* `g_pow_ne_smul_one : n ≠ 0 → gⁿ ≠ c • 1` for every `c : ℂ`:
  **no positive power of the braid word `σ₁σ₂⁻¹` is a scalar matrix**; in particular
  `g_pow_ne_one : n ≠ 0 → gⁿ ≠ 1` (infinite order).
* `g_pow_not_proportional : m ≠ n → gᵐ ≠ c • gⁿ` (infinite order in `PGL₂(ℂ)`),
  `g_pow_injective`.
* `braidImage_infinite`: the subgroup `⟨σ₁, σ₂⟩ ≤ GL₂(ℂ)` (the image of `B₃`) is infinite.
* `braidImage_projective_infinite`: for every finite set `T` of matrices some element of
  `⟨σ₁, σ₂⟩` is not a scalar multiple of any element of `T`, i.e. the projective image
  is infinite.

## Method
Cayley–Hamilton gives `g² = t g - 1` with `t = 2 - φ`, so `τₙ = tr gⁿ` satisfies
`τₙ₊₂ = t τₙ₊₁ - τₙ`, `τ₀ = 2`, `τ₁ = t`. Hence `τₙ = xₙ + yₙ φ` with integers `(xₙ, yₙ)`
given by an explicit integer recursion `ab` (`τ_eq`). The *same* integers evaluated at the
Galois conjugate `ψ = 1 - φ` give a sequence with ratio-parameter `2 - ψ = φ² > 2`, which is
strictly increasing and `> 2` for `n ≥ 1` (`conj_gt_two`). If `gⁿ = c • 1` then `det` gives
`c = ±1`, so `xₙ + yₙ φ = ±2`; irrationality of `φ` forces `yₙ = 0`, `xₙ = ±2`, contradicting
`xₙ + yₙ ψ > 2`. (This is the elementary form of "a conjugate of `ν + ν⁻¹` has modulus `> 2`,
so the eigenvalue `ν` of `g` is not a root of unity".)

## Not proved here
Density of the image in `SU(2)` (Freedman–Larsen–Wang universality) is **not** proved:
it needs the classification of closed subgroups of `SU(2)` / `SO(3)` (finite subgroups are
cyclic, dihedral, `A₄`, `S₄`, `A₅`; an infinite closed subgroup is `U(1)`-type, its
normaliser, or everything), which is not available in Mathlib. Only infinitude of the
(projective) image is established.
-/

namespace APEX.Anyon.Universality

open Complex Real Matrix APEX.Anyon.Fibonacci

/-- The explicit inverse of `σ₁`. -/
noncomputable def σ₁i : Matrix (Fin 2) (Fin 2) ℂ := !![-ζbar, 0; 0, ζbar ^ 3]

theorem σ₁_eq : σ₁ = !![-ζ, 0; 0, ζ ^ 3] := by
  rw [σ₁, exp_neg_four, exp_three]; rfl

theorem σ₁_mul_σ₁i : σ₁ * σ₁i = 1 := by
  rw [σ₁_eq, σ₁i, Matrix.mul_fin_two, Matrix.one_fin_two]
  have h := ζ_mul_ζbar
  congr 1; simp
  exact ⟨h, by rw [← mul_pow, h, one_pow]⟩

/-- The explicit inverse `F σ₁⁻¹ F` of `σ₂`. -/
noncomputable def σ₂i : Matrix (Fin 2) (Fin 2) ℂ := Fc * σ₁i * Fc

theorem σ₂_mul_σ₂i : σ₂ * σ₂i = 1 := by
  rw [σ₂, σ₂i]
  calc Fc * σ₁ * Fc * (Fc * σ₁i * Fc) = Fc * σ₁ * (Fc * Fc) * σ₁i * Fc := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by rw [Fc_mul_self, Matrix.mul_one, Matrix.mul_assoc Fc σ₁ σ₁i, σ₁_mul_σ₁i,
        Matrix.mul_one, Fc_mul_self]

/-- The braid word `g = σ₁ σ₂⁻¹`. -/
noncomputable def g : Matrix (Fin 2) (Fin 2) ℂ := σ₁ * σ₂i

theorem det_g : g.det = 1 := by
  have h1 := congrArg Matrix.det σ₁_mul_σ₁i
  have h2 := congrArg Matrix.det Fc_mul_self
  simp only [det_mul, det_one] at h1 h2
  rw [g, σ₂i]; simp only [det_mul]
  linear_combination σ₁.det * σ₁i.det * h2 + h1

theorem trace_g : g.trace = 2 - (goldenRatio : ℂ) := by
  have hz := ζ_mul_ζbar
  have hg := gold_eq_ζ
  have hs : (sφ : ℂ) ^ 2 = ((goldenRatio⁻¹ : ℝ) : ℂ) := by exact_mod_cast sφ_sq
  have hq : ((goldenRatio⁻¹ : ℝ) : ℂ) ^ 2 + ((goldenRatio⁻¹ : ℝ) : ℂ) = 1 := by
    exact_mod_cast inv_gold_sq
  have hpq : (goldenRatio : ℂ) * ((goldenRatio⁻¹ : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_inv]; exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr goldenRatio_pos.ne')
  rw [g, σ₂i, σ₁_eq, σ₁i, Fc, Fm2]
  generalize ((goldenRatio⁻¹ : ℝ) : ℂ) = q at *
  generalize ((goldenRatio : ℝ) : ℂ) = p at *
  generalize (sφ : ℂ) = s at *
  simp only [Matrix.mul_fin_two, Matrix.trace_fin_two_of]
  linear_combination (q ^ 2 + q ^ 2 * ((ζ * ζbar) ^ 2 + ζ * ζbar + 1) - q * (ζ ^ 2 + ζbar ^ 2)
      + 2 * q) * hz - ζ * ζbar * (ζ ^ 2 + ζbar ^ 2) * hs + q * (ζ + ζbar + p) * hg + 2 * hq
      - p * hpq

/-! ## Cayley–Hamilton and the trace recursion -/

theorem cayley_hamilton_two (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A * A = A.trace • A - A.det • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two, Matrix.det_fin_two] <;> ring

theorem g_sq : g * g = (2 - (goldenRatio : ℂ)) • g - 1 := by
  rw [cayley_hamilton_two, trace_g, det_g, one_smul]

/-- `τ n = tr (gⁿ)`. -/
noncomputable def τ (n : ℕ) : ℂ := (g ^ n).trace

theorem τ_rec (n : ℕ) : τ (n + 2) = (2 - (goldenRatio : ℂ)) * τ (n + 1) - τ n := by
  have h : g ^ (n + 2) = (2 - (goldenRatio : ℂ)) • g ^ (n + 1) - g ^ n := by
    rw [pow_add, pow_two, g_sq, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, pow_succ]
  rw [τ, τ, τ, h, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]

/-! ## The integer model `ℤ[φ]` of the trace sequence -/

/-- Multiplication by `2 - φ` on `x + y φ` (using `φ² = φ + 1`). -/
def mulT (v : ℤ × ℤ) : ℤ × ℤ := (2 * v.1 - v.2, v.2 - v.1)

/-- Coordinates of `τ n` in the basis `1, φ`. -/
def ab : ℕ → ℤ × ℤ
  | 0 => (2, 0)
  | 1 => (2, -1)
  | (n + 2) => mulT (ab (n + 1)) - ab n

/-- Evaluation `x + y r`. -/
def E (r : ℝ) (v : ℤ × ℤ) : ℝ := v.1 + v.2 * r

theorem E_rec {r : ℝ} (hr : r ^ 2 = r + 1) (n : ℕ) :
    E r (ab (n + 2)) = (2 - r) * E r (ab (n + 1)) - E r (ab n) := by
  simp only [ab, E, mulT, Prod.fst_sub, Prod.snd_sub]; push_cast
  linear_combination ((ab (n + 1)).2 : ℝ) * hr

theorem τ_eq (n : ℕ) : τ n = (E goldenRatio (ab n) : ℂ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [τ, E, ab]
    | 1, _ => simp [τ, E, ab, trace_g]; ring
    | (n + 2), ih =>
      rw [τ_rec, E_rec goldenRatio_sq, ih n (by omega), ih (n + 1) (by omega)]; push_cast; ring

/-- The Galois-conjugate sequence `x_n + y_n ψ` grows: it is `> 2` for `n ≥ 1`. -/
theorem conj_gt (n : ℕ) : 2 ≤ E goldenConj (ab n) ∧
    goldenRatio - 1 ≤ E goldenConj (ab (n + 1)) - E goldenConj (ab n) := by
  have hψ : goldenConj = 1 - goldenRatio := by linarith [goldenRatio_add_goldenConj]
  have h1 : (1 : ℝ) < goldenRatio := one_lt_goldenRatio
  induction n with
  | zero => simp [E, ab]; rw [hψ]; linarith
  | succ n ih =>
    obtain ⟨h0, hd⟩ := ih
    refine ⟨by linarith, ?_⟩
    rw [E_rec goldenConj_sq, hψ]
    rw [hψ] at hd h0
    nlinarith

theorem conj_gt_two (n : ℕ) (hn : n ≠ 0) : 2 < E goldenConj (ab n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have := conj_gt m
  linarith [one_lt_goldenRatio]

/-- `tr (gⁿ) ≠ ± 2` for `n ≥ 1`. -/
theorem τ_ne_pm_two (n : ℕ) (hn : n ≠ 0) (c : ℂ) (hc : c ^ 2 = 1) : τ n ≠ 2 * c := by
  intro h
  have hc' : c = 1 ∨ c = -1 := by
    have : (c - 1) * (c + 1) = 0 := by linear_combination hc
    rcases mul_eq_zero.mp this with h | h
    · left; linear_combination h
    · right; linear_combination h
  obtain ⟨k, hk, hkc⟩ : ∃ k : ℤ, (k = 2 ∨ k = -2) ∧ (k : ℂ) = 2 * c := by
    rcases hc' with rfl | rfl
    · exact ⟨2, Or.inl rfl, by norm_num⟩
    · exact ⟨-2, Or.inr rfl, by norm_num⟩
  rw [τ_eq, ← hkc] at h
  have hr : E goldenRatio (ab n) = k := by exact_mod_cast h
  have hy : (ab n).2 = 0 := by
    by_contra hy
    have hirr := (goldenRatio_irrational.intCast_mul hy).intCast_add (ab n).1
    exact hirr.ne_int k (by rw [← hr, E])
  have hx : ((ab n).1 : ℝ) = k := by rw [← hr, E, hy]; simp
  have hc2 := conj_gt_two n hn
  rw [E, hy, hx] at hc2
  rcases hk with rfl | rfl <;> norm_num at hc2

/-! ## Infinite order -/

/-- **No positive power of `g = σ₁ σ₂⁻¹` is a scalar matrix.** -/
theorem g_pow_ne_smul_one (n : ℕ) (hn : n ≠ 0) (c : ℂ) :
    g ^ n ≠ c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  intro h
  have hdet : c ^ 2 = 1 := by
    have := congrArg Matrix.det h
    rw [det_pow, det_g, one_pow, det_smul, det_one, Fintype.card_fin, mul_one] at this
    exact this.symm
  apply τ_ne_pm_two n hn c hdet
  rw [τ, h, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]; push_cast; ring

/-- In particular `gⁿ ≠ 1` for `n ≥ 1`: `g` has infinite order. -/
theorem g_pow_ne_one (n : ℕ) (hn : n ≠ 0) : g ^ n ≠ 1 := by
  simpa using g_pow_ne_smul_one n hn 1

theorem σ₂_inv : σ₂⁻¹ = σ₂i := Matrix.inv_eq_right_inv σ₂_mul_σ₂i

/-- `g` is the braid word `σ₁ σ₂⁻¹`. -/
theorem g_eq : g = σ₁ * σ₂⁻¹ := by rw [σ₂_inv, g]

theorem isUnit_g_pow (n : ℕ) : IsUnit (g ^ n).det := by
  rw [det_pow, det_g, one_pow]; exact isUnit_one

/-- **Projective infinite order**: distinct powers of `g` are never proportional,
i.e. the classes of `gⁿ` in `PGL₂(ℂ)` are pairwise distinct. -/
theorem g_pow_not_proportional {m n : ℕ} (hmn : m ≠ n) (c : ℂ) : g ^ m ≠ c • g ^ n := by
  intro h
  rcases Nat.lt_or_gt_of_ne hmn with hlt | hlt
  · -- `gᵐ = c gⁿ`, `n = m + k`: `1 = c gᵏ`
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have h1 : g ^ m * 1 = g ^ m * (c • g ^ (k + 1)) := by
      rw [Matrix.mul_one, Matrix.mul_smul, ← pow_add, h, ← add_assoc]
    have h2 : (1 : Matrix (Fin 2) (Fin 2) ℂ) = c • g ^ (k + 1) := by
      have := congrArg (fun X => (g ^ m)⁻¹ * X) h1
      simpa only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_g_pow m),
        Matrix.one_mul] using this
    have hc : c ≠ 0 := by rintro rfl; simp at h2
    apply g_pow_ne_smul_one (k + 1) (by omega) c⁻¹
    rw [h2, smul_smul, inv_mul_cancel₀ hc, one_smul]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    apply g_pow_ne_smul_one (k + 1) (by omega) c
    have h1 : g ^ n * g ^ (k + 1) = g ^ n * (c • 1) := by
      rw [← pow_add, Matrix.mul_smul, Matrix.mul_one, ← h, ← add_assoc]
    have := congrArg (fun X => (g ^ n)⁻¹ * X) h1
    simpa only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_g_pow n),
      Matrix.one_mul] using this

/-- `n ↦ gⁿ` is injective. -/
theorem g_pow_injective : Function.Injective (fun n : ℕ => g ^ n) := by
  intro m n h
  by_contra hmn
  exact g_pow_not_proportional hmn 1 (by simpa using h)

/-! ## The braid group image in `GL₂(ℂ)` -/

/-- `σ₁` as an element of `GL₂(ℂ)`. -/
noncomputable def S₁ : GL (Fin 2) ℂ :=
  ⟨σ₁, σ₁i, σ₁_mul_σ₁i, mul_eq_one_comm.mp σ₁_mul_σ₁i⟩

/-- `σ₂` as an element of `GL₂(ℂ)`. -/
noncomputable def S₂ : GL (Fin 2) ℂ :=
  ⟨σ₂, σ₂i, σ₂_mul_σ₂i, mul_eq_one_comm.mp σ₂_mul_σ₂i⟩

/-- The image of the 3-strand braid group `B₃` under the Fibonacci representation on the
2-dimensional fusion space `V^{τττ}_τ`: the subgroup of `GL₂(ℂ)` generated by `σ₁, σ₂`. -/
noncomputable def braidImage : Subgroup (GL (Fin 2) ℂ) := Subgroup.closure {S₁, S₂}

theorem coe_S₁_mul_S₂_inv_pow (n : ℕ) : (((S₁ * S₂⁻¹) ^ n : GL (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ) = g ^ n := by
  rw [Units.val_pow_eq_pow_val]; rfl

/-- **The Fibonacci braid group image is infinite.** -/
theorem braidImage_infinite : (braidImage : Set (GL (Fin 2) ℂ)).Infinite := by
  have hmem : S₁ * S₂⁻¹ ∈ braidImage :=
    Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
      (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (S₁ * S₂⁻¹) ^ n) ?_
    (fun n => Subgroup.pow_mem _ hmem n)
  intro m n h
  apply g_pow_injective
  simpa only [coe_S₁_mul_S₂_inv_pow] using congrArg Units.val h

/-- **The projective image is infinite**: for every finite set `T` of matrices there is an
element of the braid image not proportional to any member of `T`. Hence the image of
`braidImage` in `PGL₂(ℂ)` (and in `PU(2) ≅ SO(3)`) is infinite. -/
theorem braidImage_projective_infinite (T : Set (Matrix (Fin 2) (Fin 2) ℂ)) (hT : T.Finite) :
    ∃ x ∈ braidImage, ∀ A ∈ T, ∀ c : ℂ, (x : Matrix (Fin 2) (Fin 2) ℂ) ≠ c • A := by
  by_contra hcon
  simp only [not_exists, not_and, not_forall, not_not] at hcon
  have hmem : ∀ n : ℕ, (S₁ * S₂⁻¹) ^ n ∈ braidImage := fun n =>
    Subgroup.pow_mem _ (Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
      (Subgroup.inv_mem _ (Subgroup.subset_closure (by simp)))) n
  have hch : ∀ n : ℕ, ∃ A ∈ T, ∃ c : ℂ, g ^ n = c • A := fun n => by
    obtain ⟨A, hA, c, hc⟩ := hcon _ (hmem n)
    exact ⟨A, hA, c, by rw [← coe_S₁_mul_S₂_inv_pow]; exact hc⟩
  choose F hF c hc using hch
  have : Finite T := hT.to_subtype
  obtain ⟨m, n, hmn, heq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (⟨F n, hF n⟩ : T))
  have heq' : F m = F n := congrArg Subtype.val heq
  have hcn : c n ≠ 0 := by
    intro h0
    have := congrArg Matrix.det (hc n)
    rw [h0, zero_smul, det_pow, det_g, one_pow, det_zero] at this
    exact one_ne_zero this
  apply g_pow_not_proportional hmn (c m * (c n)⁻¹)
  rw [hc m, hc n, smul_smul, heq', mul_assoc, inv_mul_cancel₀ hcn, mul_one]

end APEX.Anyon.Universality

