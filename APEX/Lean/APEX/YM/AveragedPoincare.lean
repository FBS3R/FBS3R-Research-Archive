import APEX.YM.SpectralGap
import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.Complex.Exponential

/-!
# The abstract core of "averaged cube condition ⇒ transfer-matrix gap"
(hexagon 2610.00341v7, Definition 62, Lemma 63, Theorem 64, Corollary 65, Theorem 66,
Proposition `prop:gapdecay`)

**Scope.** These are finite-dimensional linear-algebra and real-arithmetic facts that the
paper's argument uses. **Nothing here proves the averaged condition `BP(n, ϖ)` for the Wilson
measure, nor any Yang–Mills mass gap.** `BP` along the continuum tuning is open; the authors
say so themselves. The gap of the resampling generator `L` (or of the cube chain `𝒦`) is
**not** the gap of the transfer matrix `T`. In the paper the passage between them goes
through two inputs, and both appear here only as explicit hypotheses:
* locality of the cube moves (Lemma 63, finite speed), here the bounds `δ t` in `cov_bound`;
* reflection positivity / OS reconstruction, which turns a covariance into
  `⟪Ψ, T^t Ψ⟫`; here it is the decay hypothesis `hdec` of `eigen_abs_le_of_decay` and
  `physical_decay_of_lattice_decay`.

Setting: `E` is a finite-dimensional complex inner product space, the model of
`L²(μ)` restricted to the gauge-invariant functions `𝒜`. `𝟙 = one` is a unit vector (the
constant function), with mean `ω(f) = ⟪𝟙, f⟫`, `Var f = ‖f - ω(f)𝟙‖²`, and
`P : ι → E →L E` is a finite family of orthogonal projections with `P_x 𝟙 = 𝟙`
(`Projections`; these are the conditional expectations `𝒫_x`).

## 1. Poincaré inequality ⇔ generator gap ⇒ variance decay
* `dirichlet_eq`: `Σ_x ‖f - P_x f‖² = Re⟪f, L f⟫`, with `L = Σ_x (I - P_x)` (`gen`);
  `gen_symm`, `gen_one`, `dirichlet_center`.
* `poincare_iff_gap` (`w > 0`): `(∀ f, ϖ Var f ≤ w Σ_x ‖f - P_x f‖²)` ⇔ every eigenvalue `λ`
  of `L` on `𝟙^⊥` has `ϖ ≤ w λ`. This is Definition 62, with `w = n⁻⁴`.
* `var_heat_le`: under the Poincaré inequality, `Var(e^{-tL} f) ≤ e^{-2(ϖ/w)t} Var f`
  (`t ≥ 0`). Auxiliary: `norm_heat_sq` (`‖e^{-tA}ψ‖² = Re⟪ψ, e^{-2tA}ψ⟫`) and
  `inner_heat_of_null` (the flow preserves the mean).

## 2. The discrete cube chain `𝒦 = |X|⁻¹ Σ_x P_x` (proof of Theorem 64)
* `chain_symm`, `chain_one`, `re_inner_chain_nonneg` (`𝒦 ≥ 0`), and
  `re_inner_id_sub_chain` (`Re⟪f, (I-𝒦)f⟫ = |X|⁻¹ Σ_x ‖f - P_x f‖²`).
* `chain_spectrum`: the eigenvalues of `𝒦` on `𝟙^⊥` lie in `[0, 1 - ε]`, `ε = ϖ/(w|X|)`
  (the paper's `ε = ϖ n⁴/|X|`).
* `chain_pow_contract`: `‖𝒦^T h‖ ≤ e^{-εT} ‖h‖` for `h ⊥ 𝟙`.

## 3. The decomposition of Theorem 64
* `center_decomp`: `f - ωf = K^T(f - ωf) + Σ_{t<T} K^t (I - K) f` (for any `K` with `K𝟙 = 𝟙`).
* `cov_decomp`: `Cov(f,g) = ⟪K^T(f-ωf), g-ωg⟫ + Σ_{t<T} ⟪K^t f, (I-K) g⟫` (`K` symmetric).
* `cov_bound`: under the Poincaré inequality and **hypothesised** local-part bounds
  `|⟪𝒦^t f, (I-𝒦)g⟫| ≤ δ t`,
  `|Cov(f,g)| ≤ e^{-εT}‖f-ωf‖‖g-ωg‖ + Σ_{t<T} δ t`.
* `poisson_tail_le`, `pow_div_factorial_le`, `poisson_tail_exp`: the tail arithmetic used to
  choose `T`. If `k ≥ 1` and `0 ≤ z ≤ k/e²`, then `Σ_{m=k}^{k+N-1} z^m/m! ≤ e^{-k(1-e^{-2})}`.

## 4. Two-point decay on a spanning family ⇒ transfer-matrix gap (Prop. `prop:gapdecay`)
* `le_one_of_pow_le_linear`: `r^n ≤ A + Bn` for all `n` forces `r ≤ 1`.
* `eigen_abs_le_of_decay`: `T` symmetric, and `S` such that no nonzero `v ⊥ Ω` is orthogonal
  to all of `S`. If `Re⟪ψ, T^n ψ⟫ ≤ (A_ψ + B_ψ n) e^{-mn}` for each `ψ ∈ S`, then every
  eigenvalue of `T` on `Ω^⊥` has `|λ| ≤ e^{-m}`. Polynomial prefactors are allowed, as in
  `C(1+d)` of Theorem 64. The spanning hypothesis cannot be dropped (the paper's `ℂ³` example).
* `transfer_gap_iff_decay`: the equivalence, for `T Ω = Ω` and nonnegative spectrum on `Ω^⊥`.

## 5. The constant of Theorem 66
* `qn n = (2 + 1/n)^4`; `qn_bounds`: `16 < q_n ≤ 625/16` for `n ≥ 2`.
* `lattice_rate_ge`: `ϖ/(e² q_n n) ≥ 16ϖ/(625 e² n)` (Corollary 65).
* `physical_rate_le`: if `n a ≤ ℓ`, then `(ϖ/(e² q_n n))·(τ/a) ≥ (16ϖ/(625e²ℓ))·τ`.
* `physical_decay_of_lattice_decay`: per-step decay at rate `m_n` on a spanning family, plus
  `n a ≤ ℓ`, gives `Re⟪ψ, T^t ψ⟫ ≤ e^{-m_*·(t a)}‖ψ‖²` with `m_* = 16ϖ/(625e²ℓ)`,
  uniformly in `a`.

## 6. Non-vacuity
* `meanProj_projections`, `meanProj_poincare`: with `P_x = (f ↦ ω(f)𝟙)` the hypotheses hold
  and the Poincaré inequality holds with `ϖ = w|X| > 0`.

## Not formalised
* The finite-speed Lemma 63, i.e. the bounds `δ t` for the actual cube moves on a lattice.
* Reflection positivity and the reconstruction `⟪Ψ_F, T^t Ψ_H⟫ = ω(θ(F̄) τ_t H)`.
* Infinite-volume torus limits and density in `L²(ω)`.
* The continuum limit (Definition 44). For the continuum part see `SpectralGap.lean` §4.
* `BP(n_k, ϖ)` itself.
-/

open scoped InnerProductSpace
open Module Finset

namespace APEX.YM.AveragedPoincare

set_option linter.unusedSectionVars false

section Setting

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {ι : Type*} [Fintype ι]

/-- The mean `ω(f) = ⟪𝟙, f⟫`. -/
noncomputable def center (one f : E) : E := f - ⟪one, f⟫_ℂ • one

/-- `Var(f) = ‖f - ω(f) 𝟙‖²`. -/
noncomputable def var (one f : E) : ℝ := ‖center one f‖ ^ 2

/-- The Dirichlet form of the resampling dynamics, `Σ_x ‖f - P_x f‖²`. -/
noncomputable def dirichlet (P : ι → E →L[ℂ] E) (f : E) : ℝ := ∑ x, ‖f - P x f‖ ^ 2

/-- The generator `L = Σ_x (I - P_x)`. -/
noncomputable def gen (P : ι → E →L[ℂ] E) : E →L[ℂ] E := ∑ x, (1 - P x)

/-- Hypotheses: each `P x` is an orthogonal projection fixing the unit vector `𝟙`. -/
structure Projections (one : E) (P : ι → E →L[ℂ] E) : Prop where
  norm_one : ‖one‖ = 1
  symm : ∀ x, ((P x : E →L[ℂ] E) : E →ₗ[ℂ] E).IsSymmetric
  idem : ∀ x f, P x (P x f) = P x f
  fix : ∀ x, P x one = one

variable {one : E} {P : ι → E →L[ℂ] E}

lemma gen_apply (f : E) : gen P f = ∑ x, (f - P x f) := by
  simp [gen]

lemma inner_one_center (h : Projections one P) (f : E) : ⟪one, center one f⟫_ℂ = 0 := by
  simp [center, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, h.norm_one]

lemma center_of_perp {f : E} (hf : ⟪one, f⟫_ℂ = 0) : center one f = f := by
  simp [center, hf]

lemma norm_sub_proj_sq (h : Projections one P) (x : ι) (f : E) :
    ‖f - P x f‖ ^ 2 = RCLike.re ⟪f, f - P x f⟫_ℂ := by
  have h0 : ⟪P x f, f - P x f⟫_ℂ = 0 := by
    rw [show ⟪P x f, f - P x f⟫_ℂ = ⟪f, P x (f - P x f)⟫_ℂ from h.symm x f _]
    simp [map_sub, h.idem]
  rw [← @inner_self_eq_norm_sq ℂ, inner_sub_left, h0, sub_zero]

theorem dirichlet_eq (h : Projections one P) (f : E) :
    dirichlet P f = RCLike.re ⟪f, gen P f⟫_ℂ := by
  rw [gen_apply, inner_sum, map_sum]
  exact Finset.sum_congr rfl fun x _ => norm_sub_proj_sq h x f

theorem gen_symm (h : Projections one P) : ((gen P : E →L[ℂ] E) : E →ₗ[ℂ] E).IsSymmetric := by
  intro u v
  change ⟪gen P u, v⟫_ℂ = ⟪u, gen P v⟫_ℂ
  rw [gen_apply, gen_apply, sum_inner, inner_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [inner_sub_left, inner_sub_right,
    show ⟪P x u, v⟫_ℂ = ⟪u, P x v⟫_ℂ from h.symm x u v]

theorem gen_one (h : Projections one P) : gen P one = 0 := by
  simp [gen_apply, h.fix]

theorem dirichlet_center (h : Projections one P) (f : E) :
    dirichlet P (center one f) = dirichlet P f := by
  unfold dirichlet
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 2
  simp only [center, map_sub, map_smul, h.fix]
  abel

/-- `Var(f) = ‖f‖²` on `𝟙^⊥`, and `Var(f) = Re ⟪c, c⟫` with `c = f - ω(f)𝟙`. -/
lemma var_of_perp {f : E} (hf : ⟪one, f⟫_ℂ = 0) : var one f = ‖f‖ ^ 2 := by
  simp [var, center_of_perp hf]

/-- Lower bound of a symmetric operator on `Ω^⊥` from its eigenvalues there. -/
lemma re_inner_ge_of_perp_spectrum {A : E →ₗ[ℂ] E} (hA : A.IsSymmetric) {Ω : E}
    (hΩ : A Ω = 0) (m : ℝ)
    (hgap : ∀ (v : E) (lam : ℝ), v ≠ 0 → ⟪Ω, v⟫_ℂ = 0 → A v = (lam : ℂ) • v → m ≤ lam)
    {ψ : E} (hψ : ⟪Ω, ψ⟫_ℂ = 0) : m * ‖ψ‖ ^ 2 ≤ RCLike.re ⟪ψ, A ψ⟫_ℂ := by
  have hΩ' : A Ω = ((0 : ℝ) : ℂ) • Ω := by simp [hΩ]
  have := APEX.YM.re_inner_le_of_perp_spectrum hA rfl hΩ' (-A) (fun lam => -lam)
    (fun i => by
      rw [LinearMap.neg_apply, hA.apply_eigenvectorBasis rfl i, Complex.ofReal_neg, neg_smul]; rfl)
    (-m) (fun v lam hv0 hvΩ hv => by linarith [hgap v lam hv0 hvΩ hv]) hψ
  rw [LinearMap.neg_apply, inner_neg_right, map_neg] at this
  linarith

/-- **Poincaré inequality ⇔ spectral gap of the resampling generator** (abstract form of
Definition 62 = `BP(n, ϖ)` with weight `w = n⁻⁴`).  For `w > 0`:
`ϖ Var(f) ≤ w Σ_x ‖f - P_x f‖²` for all `f` iff every eigenvalue `λ` of
`L = Σ_x (I - P_x)` on `𝟙^⊥` satisfies `ϖ ≤ w λ`. -/
theorem poincare_iff_gap (h : Projections one P) {w : ℝ} (hw : 0 < w) (ϖ : ℝ) :
    (∀ f : E, ϖ * var one f ≤ w * dirichlet P f) ↔
    (∀ (v : E) (lam : ℝ), v ≠ 0 → ⟪one, v⟫_ℂ = 0 → gen P v = (lam : ℂ) • v → ϖ ≤ w * lam) := by
  constructor
  · intro hP v lam hv0 hvΩ hv
    have h1 := hP v
    rw [var_of_perp hvΩ, dirichlet_eq h,
      show ⟪v, gen P v⟫_ℂ = ⟪v, ((gen P : E →L[ℂ] E) : E →ₗ[ℂ] E) v⟫_ℂ from rfl,
      APEX.YM.inner_eigen _ hv] at h1
    have h2 : RCLike.re ((lam : ℂ) * (‖v‖ : ℂ) ^ 2) = lam * ‖v‖ ^ 2 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]; rfl
    rw [h2] at h1
    have hv2 : 0 < ‖v‖ ^ 2 := by positivity
    nlinarith
  · intro hgap f
    have hc := inner_one_center h f
    have key := re_inner_ge_of_perp_spectrum (gen_symm h) (gen_one h) (ϖ / w)
      (fun v lam hv0 hvΩ hv => by
        rw [div_le_iff₀ hw, mul_comm]; exact hgap v lam hv0 hvΩ hv) hc
    rw [← dirichlet_center h f, dirichlet_eq h]
    unfold var
    have : ϖ * ‖center one f‖ ^ 2 = w * (ϖ / w * ‖center one f‖ ^ 2) := by
      field_simp
    rw [this]
    exact mul_le_mul_of_nonneg_left key hw.le

/-! ### Heat semigroup of the resampling dynamics -/

/-- Coordinates of a diagonal operator in its eigenbasis. -/
lemma inner_basis_diag {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℂ E) (F : E →ₗ[ℂ] E)
    (c : κ → ℂ) (hF : ∀ i, F (b i) = c i • b i) (ψ : E) (i : κ) :
    ⟪b i, F ψ⟫_ℂ = c i * ⟪b i, ψ⟫_ℂ := by
  classical
  have hψ : F ψ = ∑ j, (⟪b j, ψ⟫_ℂ * c j) • b j := by
    conv_lhs => rw [← b.sum_repr' ψ]
    simp only [map_sum, map_smul, hF, smul_smul]
  rw [hψ, inner_sum]
  simp only [inner_smul_right, b.inner_eq_ite]
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
  simp [mul_comm]

/-- `‖F ψ‖² = Σ |c_i|² |⟪b_i, ψ⟫|²` for `F` diagonal in an orthonormal basis. -/
lemma norm_sq_diag {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℂ E) (F : E →ₗ[ℂ] E)
    (c : κ → ℂ) (hF : ∀ i, F (b i) = c i • b i) (ψ : E) :
    ‖F ψ‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 * ‖⟪b i, ψ⟫_ℂ‖ ^ 2 := by
  rw [← b.sum_sq_norm_inner_right (F ψ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_basis_diag b F c hF, norm_mul, mul_pow]

/-- `‖e^{-tA} ψ‖² = Re ⟪ψ, e^{-2tA} ψ⟫` for symmetric `A`. -/
theorem norm_heat_sq (A : E →L[ℂ] E) (hA : (A : E →ₗ[ℂ] E).IsSymmetric) (t : ℝ) (ψ : E) :
    ‖APEX.YM.heat A t ψ‖ ^ 2 = RCLike.re ⟪ψ, APEX.YM.heat A (2 * t) ψ⟫_ℂ := by
  rw [APEX.YM.heat_inner_eq A hA rfl, RCLike.re_to_complex, Complex.ofReal_re]
  have := norm_sq_diag (hA.eigenvectorBasis rfl) (APEX.YM.heat A t : E →ₗ[ℂ] E)
    (fun i => (Real.exp (-(t * hA.eigenvalues rfl i)) : ℂ))
    (fun i => APEX.YM.heat_apply_eigen A (hA.apply_eigenvectorBasis rfl i) t) ψ
  rw [show (APEX.YM.heat A t : E →ₗ[ℂ] E) ψ = APEX.YM.heat A t ψ from rfl] at this
  rw [this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_nat_mul]
  congr 2; push_cast; ring

/-- If `A Ω = 0` (`A` symmetric) then `⟪Ω, e^{-tA} ψ⟫ = ⟪Ω, ψ⟫`: the heat flow preserves
the mean. -/
theorem inner_heat_of_null (A : E →L[ℂ] E) (hA : (A : E →ₗ[ℂ] E).IsSymmetric) {Ω : E}
    (hΩ : A Ω = 0) (t : ℝ) (ψ : E) :
    ⟪Ω, APEX.YM.heat A t ψ⟫_ℂ = ⟪Ω, ψ⟫_ℂ := by
  set b := hA.eigenvectorBasis rfl
  set lam := hA.eigenvalues rfl
  have hb : ∀ j, (A : E →ₗ[ℂ] E) (b j) = (lam j : ℂ) • b j := hA.apply_eigenvectorBasis rfl
  have key : ∀ j, (Real.exp (-(t * lam j)) : ℂ) * ⟪Ω, b j⟫_ℂ = ⟪Ω, b j⟫_ℂ := by
    intro j
    have h1 : ⟪(A : E →ₗ[ℂ] E) Ω, b j⟫_ℂ = ⟪Ω, (A : E →ₗ[ℂ] E) (b j)⟫_ℂ := hA Ω (b j)
    rw [show (A : E →ₗ[ℂ] E) Ω = A Ω from rfl, hΩ, hb, inner_zero_left,
      inner_smul_right] at h1
    rcases mul_eq_zero.mp h1.symm with h | h
    · have : lam j = 0 := by exact_mod_cast h
      simp [this]
    · simp [h]
  have hψ : APEX.YM.heat A t ψ = ∑ j, (⟪b j, ψ⟫_ℂ * (Real.exp (-(t * lam j)) : ℂ)) • b j := by
    conv_lhs => rw [← b.sum_repr' ψ]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, APEX.YM.heat_apply_eigen A (v := b j) (lam := lam j) (hb j) t, smul_smul]
  conv_rhs => rw [← b.sum_repr' ψ]
  rw [hψ, inner_sum, inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_right, inner_smul_right, mul_assoc, key]

/-- **Variance decay of the resampling semigroup.**  Under the Poincaré inequality
`ϖ Var(f) ≤ w Σ_x ‖f - P_x f‖²` (`w > 0`), for every `t ≥ 0`
`Var(e^{-tL} f) ≤ e^{-2 (ϖ/w) t} Var(f)`. -/
theorem var_heat_le (h : Projections one P) {w ϖ : ℝ} (hw : 0 < w)
    (hP : ∀ f : E, ϖ * var one f ≤ w * dirichlet P f) (f : E) {t : ℝ} (ht : 0 ≤ t) :
    var one (APEX.YM.heat (gen P) t f) ≤ Real.exp (-(2 * (ϖ / w) * t)) * var one f := by
  have hgap := (poincare_iff_gap h hw ϖ).mp hP
  set c := center one f
  have hc : ⟪one, c⟫_ℂ = 0 := inner_one_center h f
  have hone : APEX.YM.heat (gen P) t one = one := by
    have := APEX.YM.heat_apply_eigen (gen P) (v := one) (lam := 0) (by simp [gen_one h]) t
    simpa using this
  have hdecomp : APEX.YM.heat (gen P) t f = APEX.YM.heat (gen P) t c + ⟪one, f⟫_ℂ • one := by
    have : f = c + ⟪one, f⟫_ℂ • one := by simp [c, center]
    conv_lhs => rw [this]
    rw [map_add, map_smul, hone]
  have hmean : ⟪one, APEX.YM.heat (gen P) t c⟫_ℂ = 0 := by
    rw [inner_heat_of_null _ (gen_symm h) (gen_one h), hc]
  have hcen : center one (APEX.YM.heat (gen P) t f) = APEX.YM.heat (gen P) t c := by
    rw [center, hdecomp, inner_add_right, hmean, zero_add, inner_smul_right,
      inner_self_eq_norm_sq_to_K, h.norm_one]
    simp
  unfold var
  rw [hcen, norm_heat_sq _ (gen_symm h)]
  have hg' : ∀ (v : E) (lam : ℝ), v ≠ 0 → ⟪one, v⟫_ℂ = 0 → gen P v = (lam : ℂ) • v →
      ϖ / w ≤ lam := fun v lam hv0 hvΩ hv => by
    rw [div_le_iff₀ hw, mul_comm]; exact hgap v lam hv0 hvΩ hv
  have := ((APEX.YM.heat_gap_iff (gen P) (gen_symm h) (gen_one h) (ϖ / w)).mp hg') c hc (2 * t)
    (by positivity)
  calc RCLike.re ⟪c, APEX.YM.heat (gen P) (2 * t) c⟫_ℂ ≤ ‖c‖ ^ 2 * Real.exp (-(ϖ / w * (2 * t))) :=
        this
    _ = Real.exp (-(2 * (ϖ / w) * t)) * ‖c‖ ^ 2 := by rw [mul_comm]; congr 2; ring

/-! ### The discrete cube chain `𝒦 = |X|⁻¹ Σ_x P_x` (as used in the proof of Theorem 64) -/

/-- The chain that resamples one cube chosen uniformly. -/
noncomputable def chain (P : ι → E →L[ℂ] E) : E →ₗ[ℂ] E :=
  ((Fintype.card ι : ℂ)⁻¹) • ∑ x, ((P x : E →L[ℂ] E) : E →ₗ[ℂ] E)

lemma chain_apply (f : E) : chain P f = ((Fintype.card ι : ℂ)⁻¹) • ∑ x, P x f := by
  simp [chain, LinearMap.sum_apply]

theorem chain_symm (h : Projections one P) : (chain P).IsSymmetric := by
  intro u v
  rw [chain_apply, chain_apply, inner_smul_left, inner_smul_right, sum_inner, inner_sum]
  congr 1
  · simp
  · exact Finset.sum_congr rfl fun x _ => h.symm x u v

theorem chain_one [Nonempty ι] (h : Projections one P) : chain P one = one := by
  rw [chain_apply]
  simp only [h.fix, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero),
    one_smul]

/-- `Re ⟪f, (I - 𝒦) f⟫ = |X|⁻¹ Σ_x ‖f - P_x f‖²`. -/
theorem re_inner_id_sub_chain [Nonempty ι] (h : Projections one P) (f : E) :
    RCLike.re ⟪f, f - chain P f⟫_ℂ = (Fintype.card ι : ℝ)⁻¹ * dirichlet P f := by
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have : f - chain P f = ((Fintype.card ι : ℂ)⁻¹) • ∑ x, (f - P x f) := by
    rw [chain_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, smul_sub,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hc.ne'),
      one_smul]
  rw [this, inner_smul_right, inner_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    RCLike.re_to_complex, Complex.re_ofReal_mul, dirichlet, ← RCLike.re_to_complex, map_sum]
  congr 1
  exact (Finset.sum_congr rfl fun x _ => norm_sub_proj_sq h x f).symm

/-- `𝒦 ≥ 0`: `Re ⟪f, 𝒦 f⟫ = |X|⁻¹ Σ ‖P_x f‖² ≥ 0`. -/
theorem re_inner_chain_nonneg (h : Projections one P) (f : E) :
    0 ≤ RCLike.re ⟪f, chain P f⟫_ℂ := by
  rw [chain_apply, inner_smul_right, inner_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    RCLike.re_to_complex, Complex.re_ofReal_mul]
  refine mul_nonneg (by positivity) ?_
  rw [← RCLike.re_to_complex, map_sum]
  refine Finset.sum_nonneg fun x _ => ?_
  have : ⟪f, P x f⟫_ℂ = ⟪P x f, P x f⟫_ℂ := by
    rw [show ⟪P x f, P x f⟫_ℂ = ⟪f, P x (P x f)⟫_ℂ from h.symm x f _, h.idem]
  rw [this]
  exact inner_self_nonneg

/-- **Spectrum of the cube chain on `𝟙^⊥`.**  Under `ϖ Var ≤ w Σ‖f - P_x f‖²` every eigenvalue
`μ` of `𝒦` on `𝟙^⊥` satisfies `0 ≤ μ ≤ 1 - ε` with `ε = ϖ / (w |X|)`. -/
theorem chain_spectrum [Nonempty ι] (h : Projections one P) {w ϖ : ℝ} (hw : 0 < w)
    (hP : ∀ f : E, ϖ * var one f ≤ w * dirichlet P f)
    (v : E) (mu : ℝ) (hv0 : v ≠ 0) (hvΩ : ⟪one, v⟫_ℂ = 0) (hv : chain P v = (mu : ℂ) • v) :
    0 ≤ mu ∧ mu ≤ 1 - ϖ / (w * Fintype.card ι) := by
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hv2 : 0 < ‖v‖ ^ 2 := by positivity
  have heig : RCLike.re ⟪v, chain P v⟫_ℂ = mu * ‖v‖ ^ 2 := by
    rw [APEX.YM.inner_eigen _ hv, ← Complex.ofReal_pow, ← Complex.ofReal_mul]; rfl
  constructor
  · have := re_inner_chain_nonneg h v
    rw [heig] at this
    exact nonneg_of_mul_nonneg_left this hv2
  · have h1 := re_inner_id_sub_chain h v
    rw [inner_sub_right, map_sub, heig, ← @inner_self_eq_norm_sq ℂ] at h1
    have h2 := hP v
    rw [var_of_perp hvΩ] at h2
    -- `‖v‖² - μ ‖v‖² = |X|⁻¹ D(v)` and `ϖ ‖v‖² ≤ w D(v)`
    have hD : dirichlet P v = Fintype.card ι * (‖v‖ ^ 2 - mu * ‖v‖ ^ 2) := by
      rw [← @inner_self_eq_norm_sq ℂ, h1]; field_simp
    rw [hD] at h2
    have hwc : 0 < w * Fintype.card ι := mul_pos hw hc
    have h3 : ϖ * ‖v‖ ^ 2 ≤ ((1 - mu) * (w * Fintype.card ι)) * ‖v‖ ^ 2 := by
      calc ϖ * ‖v‖ ^ 2 ≤ w * (Fintype.card ι * (‖v‖ ^ 2 - mu * ‖v‖ ^ 2)) := h2
        _ = _ := by ring
    have h4 := le_of_mul_le_mul_right h3 hv2
    have : ϖ / (w * Fintype.card ι) ≤ 1 - mu := by rw [div_le_iff₀ hwc]; exact h4
    linarith

/-- **Contraction of the cube chain on `𝟙^⊥`** (the spectral part of the proof of
Theorem 64): `‖𝒦^T h‖ ≤ e^{-εT} ‖h‖` for `h ⊥ 𝟙`, `ε = ϖ / (w |X|)`. -/
theorem chain_pow_contract [Nonempty ι] (h : Projections one P) {w ϖ : ℝ} (hw : 0 < w)
    (hP : ∀ f : E, ϖ * var one f ≤ w * dirichlet P f) {g : E} (hg : ⟪one, g⟫_ℂ = 0) (T : ℕ) :
    ‖(chain P ^ T) g‖ ≤ Real.exp (-(ϖ / (w * Fintype.card ι) * T)) * ‖g‖ := by
  set ε := ϖ / (w * Fintype.card ι)
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = max 0 (1 - ε) := ⟨_, rfl⟩
  have hB : B ≤ Real.exp (-ε) := by
    rw [hBdef]
    rcases le_total 0 (1 - ε) with h0 | h0
    · rw [max_eq_right h0]; linarith [Real.add_one_le_exp (-ε)]
    · rw [max_eq_left h0]; exact (Real.exp_pos _).le
  have hK := chain_symm h
  set b := hK.eigenvectorBasis rfl
  set lam := hK.eigenvalues rfl
  have hb : ∀ j, chain P (b j) = (lam j : ℂ) • b j := hK.apply_eigenvectorBasis rfl
  have hone' : chain P one = ((1 : ℝ) : ℂ) • one := by simp [chain_one h]
  have hsq := norm_sq_diag b (chain P ^ T) (fun j => (lam j : ℂ) ^ T)
    (fun j => APEX.YM.linpow_apply_eigen _ (hb j) T) g
  have hbound : ‖(chain P ^ T) g‖ ^ 2 ≤ (B ^ T) ^ 2 * ‖g‖ ^ 2 := by
    rw [hsq, ← b.sum_sq_norm_inner_right g, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : ⟪b j, g⟫_ℂ = 0
    · simp [hj]
    · obtain ⟨v, hv0, hvΩ, hv⟩ := APEX.YM.exists_eigvec_perp hK b lam hb hone' hg j hj
      obtain ⟨h0, h1⟩ := chain_spectrum h hw hP v (lam j) hv0 hvΩ hv
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg h0]
      have : lam j ≤ B := hBdef ▸ h1.trans (le_max_right _ _)
      exact pow_le_pow_left₀ (pow_nonneg h0 T) (pow_le_pow_left₀ h0 this T) 2
  have hB0 : 0 ≤ B := hBdef ▸ le_max_left _ _
  have hBT : 0 ≤ B ^ T := pow_nonneg hB0 T
  have h2 : ‖(chain P ^ T) g‖ ≤ B ^ T * ‖g‖ := by
    rw [← mul_pow] at hbound
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hbound
  calc ‖(chain P ^ T) g‖ ≤ B ^ T * ‖g‖ := h2
    _ ≤ Real.exp (-ε) ^ T * ‖g‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hB0 hB T) (norm_nonneg _)
    _ = Real.exp (-(ε * T)) * ‖g‖ := by rw [← Real.exp_nat_mul]; congr 2; ring

/-! ### The decomposition of the proof of Theorem 64 -/

lemma pow_apply_comm (K : E →ₗ[ℂ] E) (t : ℕ) (f : E) : (K ^ t) (K f) = K ((K ^ t) f) := by
  rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← pow_succ, ← pow_succ']

/-- **Telescoping decomposition.** For any linear `K` with `K 𝟙 = 𝟙`:
`f - ω(f)𝟙 = K^T (f - ω(f)𝟙) + Σ_{t<T} K^t (I - K) f`. -/
theorem center_decomp (K : E →ₗ[ℂ] E) (hK1 : K one = one) (f : E) (T : ℕ) :
    center one f = (K ^ T) (center one f) + ∑ t ∈ range T, (K ^ t) (f - K f) := by
  have hc : center one f - K (center one f) = f - K f := by
    simp only [center, map_sub, map_smul, hK1]; abel
  induction T with
  | zero => simp
  | succ T ih =>
    have h1 : (K ^ T) (f - K f) = (K ^ T) (center one f) - (K ^ T) (K (center one f)) := by
      rw [← hc, map_sub]
    have h2 : (K ^ (T + 1)) (center one f) = (K ^ T) (K (center one f)) := by
      rw [pow_succ, mul_apply_eq_comp]
    rw [Finset.sum_range_succ, h1, h2]
    nth_rewrite 1 [ih]
    abel

/-- **Covariance identity** (proof of Theorem 64, "the decomposition"): for symmetric `K`
with `K 𝟙 = 𝟙`,
`Cov(f, g) = ⟪K^T (f - ωf), g - ωg⟫ + Σ_{t<T} ⟪K^t f, (I - K) g⟫`,
where `Cov(f, g) = ⟪f - ωf, g - ωg⟫`. -/
theorem cov_decomp (K : E →ₗ[ℂ] E) (hK : K.IsSymmetric) (hK1 : K one = one) (f g : E) (T : ℕ) :
    ⟪center one f, center one g⟫_ℂ =
      ⟪(K ^ T) (center one f), center one g⟫_ℂ +
        ∑ t ∈ range T, ⟪(K ^ t) f, g - K g⟫_ℂ := by
  have hcg : center one g - K (center one g) = g - K g := by
    simp only [center, map_sub, map_smul, hK1]; abel
  conv_lhs => rw [center_decomp K hK1 f T]
  rw [inner_add_left, sum_inner]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_sub, inner_sub_left, ← hcg, inner_sub_right]
  congr 1
  rw [pow_apply_comm]
  exact hK _ _

/-- **Abstract skeleton of Theorem 64.**  Under the Poincaré inequality
`ϖ Var ≤ w Σ_x ‖f - P_x f‖²`, for every `T` and every bounds `δ t` on the "local part"
`|⟪𝒦^t f, (I - 𝒦) g⟫| ≤ δ t` (`t < T`),
`|Cov(f, g)| ≤ e^{-εT} ‖f - ωf‖ ‖g - ωg‖ + Σ_{t<T} δ t`, `ε = ϖ / (w |X|)`.
The bounds `δ t` are the finite-speed (locality) input of Lemma 63; they are a
hypothesis here, not proved. -/
theorem cov_bound [Nonempty ι] (h : Projections one P) {w ϖ : ℝ} (hw : 0 < w)
    (hP : ∀ f : E, ϖ * var one f ≤ w * dirichlet P f) (f g : E) (T : ℕ) (δ : ℕ → ℝ)
    (hδ : ∀ t < T, ‖⟪(chain P ^ t) f, g - chain P g⟫_ℂ‖ ≤ δ t) :
    ‖⟪center one f, center one g⟫_ℂ‖ ≤
      Real.exp (-(ϖ / (w * Fintype.card ι) * T)) * ‖center one f‖ * ‖center one g‖ +
        ∑ t ∈ range T, δ t := by
  rw [cov_decomp (chain P) (chain_symm h) (chain_one h) f g T]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_inner_le_norm _ _).trans ?_
    exact mul_le_mul_of_nonneg_right
      (chain_pow_contract h hw hP (inner_one_center h f) T) (norm_nonneg _)
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun t ht => hδ t (Finset.mem_range.mp ht))

end Setting

/-! ## Poisson tail (choice of `T` in the proof of Theorem 64) -/

/-- `Σ_{m=k}^{k+N-1} z^m / m! ≤ (z^k / k!) e^z` for `z ≥ 0`. -/
theorem poisson_tail_le {z : ℝ} (hz : 0 ≤ z) (k N : ℕ) :
    ∑ j ∈ range N, z ^ (k + j) / ((k + j).factorial : ℝ) ≤
      z ^ k / (k.factorial : ℝ) * Real.exp z := by
  calc ∑ j ∈ range N, z ^ (k + j) / ((k + j).factorial : ℝ)
      ≤ ∑ j ∈ range N, z ^ k / (k.factorial : ℝ) * (z ^ j / (j.factorial : ℝ)) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hf : ((k.factorial * j.factorial : ℕ) : ℝ) ≤ ((k + j).factorial : ℝ) := by
          exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _)
            (Nat.factorial_mul_factorial_dvd_factorial_add k j)
        rw [div_mul_div_comm, ← pow_add]
        push_cast at hf
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) hf
    _ = z ^ k / (k.factorial : ℝ) * ∑ j ∈ range N, z ^ j / (j.factorial : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ z ^ k / (k.factorial : ℝ) * Real.exp z :=
        mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hz N) (by positivity)

/-- `z^k / k! ≤ (e z / k)^k` (from `k^k / k! ≤ e^k`). -/
theorem pow_div_factorial_le {z : ℝ} (hz : 0 ≤ z) {k : ℕ} (hk : 0 < k) :
    z ^ k / (k.factorial : ℝ) ≤ (Real.exp 1 * z / k) ^ k := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 := Real.pow_div_factorial_le_exp (x := (k : ℝ)) (le_of_lt hk') k
  -- `k^k / k! ≤ e^k`
  have h2 : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp 1 ^ k := by
    rw [← Real.exp_nat_mul, mul_one]; exact h1
  have hkk : (0 : ℝ) < (k : ℝ) ^ k := by positivity
  rw [div_pow, mul_pow]
  have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [div_le_div_iff₀ hfac hkk]
  rw [div_le_iff₀ hfac] at h2
  nlinarith [pow_nonneg hz k]

/-- **The tail estimate of Theorem 64.** For `k ≥ 1` and `0 ≤ z ≤ k / e²`,
`Σ_{m=k}^{k+N-1} z^m/m! ≤ e^{-k(1 - e^{-2})}`. -/
theorem poisson_tail_exp {z : ℝ} (hz : 0 ≤ z) {k : ℕ} (hk : 0 < k)
    (hzk : z ≤ k / Real.exp 2) (N : ℕ) :
    ∑ j ∈ range N, z ^ (k + j) / ((k + j).factorial : ℝ) ≤
      Real.exp (-(k * (1 - Real.exp (-2)))) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine (poisson_tail_le hz k N).trans ?_
  have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have hbase : Real.exp 1 * z / k ≤ Real.exp (-1) := by
    rw [div_le_iff₀ hk', Real.exp_neg]
    have : z * Real.exp 2 ≤ k := by rwa [le_div_iff₀ (Real.exp_pos 2)] at hzk
    rw [he2] at this
    have he1 := Real.exp_pos 1
    field_simp
    nlinarith
  have h1 : (Real.exp 1 * z / k) ^ k ≤ Real.exp (-1) ^ k :=
    pow_le_pow_left₀ (by positivity) hbase k
  have h2 : Real.exp z ≤ Real.exp (k * Real.exp (-2)) := by
    apply Real.exp_le_exp.mpr
    rw [Real.exp_neg, ← div_eq_mul_inv]; exact hzk
  calc z ^ k / (k.factorial : ℝ) * Real.exp z
      ≤ (Real.exp 1 * z / k) ^ k * Real.exp (k * Real.exp (-2)) :=
        mul_le_mul (pow_div_factorial_le hz hk) h2 (by positivity) (by positivity)
    _ ≤ Real.exp (-1) ^ k * Real.exp (k * Real.exp (-2)) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = Real.exp (-(k * (1 - Real.exp (-2)))) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring


/-! ## From decay of two-point functions to the transfer-matrix gap (Proposition `prop:gapdecay`) -/

/-- If `r ≥ 0` and `r^n ≤ A + B n` for all `n`, then `r ≤ 1`. -/
theorem le_one_of_pow_le_linear {r A B : ℝ} (h : ∀ n : ℕ, r ^ n ≤ A + B * n) :
    r ≤ 1 := by
  by_contra hr1
  push Not at hr1
  have t1 := tendsto_pow_const_div_const_pow_of_one_lt 1 hr1
  have t0 := tendsto_pow_const_div_const_pow_of_one_lt 0 hr1
  have tl : Filter.Tendsto (fun n : ℕ => (A + B * (n : ℝ)) / r ^ n) Filter.atTop (nhds 0) := by
    have := (t0.const_mul A).add (t1.const_mul B)
    simp only [pow_zero, pow_one, mul_zero, add_zero] at this
    refine this.congr fun n => ?_
    field_simp
  have hev : ∀ᶠ n : ℕ in Filter.atTop, (A + B * (n : ℝ)) / r ^ n < 1 :=
    tl.eventually (gt_mem_nhds one_pos)
  obtain ⟨n, hn⟩ := hev.exists
  have hpos : 0 < r ^ n := pow_pos (by linarith) n
  rw [div_lt_one hpos] at hn
  linarith [h n]

section Transfer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- **Decay on a spanning family forces the gap** (finite-dimensional form of
Proposition `prop:gapdecay`, (b) ⇒ (a)).  Let `T` be symmetric and `S` a family of vectors
such that no nonzero `v ⊥ Ω` is orthogonal to all of `S` (i.e. `S` spans `Ω^⊥` modulo `Ω`).
If for each `ψ ∈ S` there are constants with
`Re ⟪ψ, T^n ψ⟫ ≤ (A_ψ + B_ψ n) e^{-m n}` for all `n`
(the polynomial prefactor `C_F (1 + t)` of Theorem 64 is allowed), then every eigenvalue
`λ` of `T` on `Ω^⊥` has `|λ| ≤ e^{-m}`.  One vector is not enough (see the `ℂ³` example
after Proposition `prop:gapdecay`); the spanning hypothesis is essential. -/
theorem eigen_abs_le_of_decay {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric) {Ω : E} (S : Set E)
    (hspan : ∀ v : E, ⟪Ω, v⟫_ℂ = 0 → (∀ ψ ∈ S, ⟪v, ψ⟫_ℂ = 0) → v = 0) (m : ℝ)
    (hdec : ∀ ψ ∈ S, ∃ A B : ℝ, ∀ n : ℕ,
      RCLike.re ⟪ψ, (T ^ n) ψ⟫_ℂ ≤ (A + B * n) * Real.exp (-(m * n)))
    (v : E) (lam : ℝ) (hv0 : v ≠ 0) (hvΩ : ⟪Ω, v⟫_ℂ = 0) (hv : T v = (lam : ℂ) • v) :
    |lam| ≤ Real.exp (-m) := by
  obtain ⟨ψ, hψS, hψ⟩ : ∃ ψ ∈ S, ⟪v, ψ⟫_ℂ ≠ 0 := by
    by_contra hc; push Not at hc; exact hv0 (hspan v hvΩ hc)
  obtain ⟨A, B, hAB⟩ := hdec ψ hψS
  set c := ‖⟪v, ψ⟫_ℂ‖ ^ 2
  have hc : 0 < c := by positivity
  have hv2 : 0 < ‖v‖ ^ 2 := by positivity
  -- `|λ|^{2n} c ≤ ‖v‖² ‖T^n ψ‖² = ‖v‖² Re⟪ψ, T^{2n} ψ⟫`
  have key : ∀ n : ℕ, (lam ^ 2) ^ n * c ≤ ‖v‖ ^ 2 * RCLike.re ⟪ψ, (T ^ (2 * n)) ψ⟫_ℂ := by
    intro n
    have hsym := hT.pow n
    have h1 : ⟪v, (T ^ n) ψ⟫_ℂ = (lam : ℂ) ^ n * ⟪v, ψ⟫_ℂ := by
      rw [← hsym v ψ, APEX.YM.linpow_apply_eigen T hv n, inner_smul_left, map_pow,
        Complex.conj_ofReal]
    have h2 : RCLike.re ⟪ψ, (T ^ (2 * n)) ψ⟫_ℂ = ‖(T ^ n) ψ‖ ^ 2 := by
      rw [two_mul, pow_add, mul_apply_eq_comp, ← hsym ψ, ← @inner_self_eq_norm_sq ℂ]
    have h3 := norm_inner_le_norm (𝕜 := ℂ) v ((T ^ n) ψ)
    rw [h1, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs] at h3
    rw [h2]
    have h4 := pow_le_pow_left₀ (by positivity) h3 2
    calc (lam ^ 2) ^ n * c = (|lam| ^ n * ‖⟪v, ψ⟫_ℂ‖) ^ 2 := by
          have hl : (lam ^ 2) ^ n = (|lam| ^ n) ^ 2 := by
            rw [← sq_abs, ← pow_mul, ← pow_mul, mul_comm]
          rw [mul_pow, hl]
      _ ≤ (‖v‖ * ‖(T ^ n) ψ‖) ^ 2 := h4
      _ = ‖v‖ ^ 2 * ‖(T ^ n) ψ‖ ^ 2 := by ring
  -- hence `(λ² e^{2m})^n ≤ (‖v‖²/c)(A + 2B n)`
  have hlin : ∀ n : ℕ, (lam ^ 2 * Real.exp (2 * m)) ^ n ≤
      ‖v‖ ^ 2 / c * A + (‖v‖ ^ 2 / c * (2 * B)) * n := by
    intro n
    have h1 := key n
    have h2 := hAB (2 * n)
    have hE : Real.exp (-(m * ((2 * n : ℕ) : ℝ))) * Real.exp (2 * m) ^ n = 1 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf; exact Real.exp_zero
    have h3 : (lam ^ 2) ^ n * c ≤ ‖v‖ ^ 2 * ((A + B * ((2 * n : ℕ) : ℝ)) *
        Real.exp (-(m * ((2 * n : ℕ) : ℝ)))) :=
      h1.trans (mul_le_mul_of_nonneg_left h2 hv2.le)
    have hEp : 0 < Real.exp (2 * m) ^ n := pow_pos (Real.exp_pos _) n
    have h4 := mul_le_mul_of_nonneg_right h3 hEp.le
    rw [mul_pow]
    have h5 : (lam ^ 2) ^ n * Real.exp (2 * m) ^ n * c ≤ ‖v‖ ^ 2 * (A + B * ((2 * n : ℕ) : ℝ)) := by
      calc (lam ^ 2) ^ n * Real.exp (2 * m) ^ n * c
          = (lam ^ 2) ^ n * c * Real.exp (2 * m) ^ n := by ring
        _ ≤ _ := h4
        _ = ‖v‖ ^ 2 * (A + B * ((2 * n : ℕ) : ℝ)) *
              (Real.exp (-(m * ((2 * n : ℕ) : ℝ))) * Real.exp (2 * m) ^ n) := by ring
        _ = _ := by rw [hE, mul_one]
    rw [← le_div_iff₀ hc] at h5
    calc (lam ^ 2) ^ n * Real.exp (2 * m) ^ n ≤ ‖v‖ ^ 2 * (A + B * ((2 * n : ℕ) : ℝ)) / c := h5
      _ = _ := by push_cast; ring
  have hr := le_one_of_pow_le_linear hlin
  -- `λ² e^{2m} ≤ 1` ⇒ `|λ| ≤ e^{-m}`
  have : lam ^ 2 ≤ Real.exp (-m) ^ 2 := by
    rw [← Real.exp_nat_mul]
    have he : Real.exp (2 * m) * Real.exp ((2 : ℕ) * -m) = 1 := by
      rw [← Real.exp_add]; push_cast; ring_nf; exact Real.exp_zero
    nlinarith [Real.exp_pos (2 * m), Real.exp_pos ((2 : ℕ) * -m)]
  exact abs_le_of_sq_le_sq' this (Real.exp_pos _).le |>.2 |> fun h2 =>
    abs_le.mpr ⟨(abs_le_of_sq_le_sq' this (Real.exp_pos _).le).1, h2⟩

/-- **Equivalence (finite-dimensional Proposition `prop:gapdecay`).**  For `T` symmetric with
`T Ω = Ω` and nonnegative spectrum on `Ω^⊥`, the following are equivalent:
(a) every eigenvalue of `T` on `Ω^⊥` is `≤ e^{-m}`;
(b) for every `ψ ⊥ Ω` there are `A, B` with `Re⟪ψ, T^n ψ⟫ ≤ (A + B n) e^{-mn}` for all `n`. -/
theorem transfer_gap_iff_decay {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric) {Ω : E} (hΩ : T Ω = Ω)
    (hpos : ∀ (v : E) (lam : ℝ), v ≠ 0 → ⟪Ω, v⟫_ℂ = 0 → T v = (lam : ℂ) • v → 0 ≤ lam)
    (m : ℝ) :
    (∀ (v : E) (lam : ℝ), v ≠ 0 → ⟪Ω, v⟫_ℂ = 0 → T v = (lam : ℂ) • v → lam ≤ Real.exp (-m)) ↔
    (∀ ψ : E, ⟪Ω, ψ⟫_ℂ = 0 → ∃ A B : ℝ, ∀ n : ℕ,
      RCLike.re ⟪ψ, (T ^ n) ψ⟫_ℂ ≤ (A + B * n) * Real.exp (-(m * n))) := by
  constructor
  · intro hgap ψ hψ
    refine ⟨‖ψ‖ ^ 2, 0, fun n => ?_⟩
    have := APEX.YM.transfer_bound hT hΩ (lam₂ := Real.exp (-m))
      (fun v lam hv0 hvΩ hv => ⟨hpos v lam hv0 hvΩ hv, hgap v lam hv0 hvΩ hv⟩) hψ n
    rw [← Real.exp_nat_mul] at this
    simpa [mul_comm, mul_left_comm] using this
  · intro hdec v lam hv0 hvΩ hv
    have := eigen_abs_le_of_decay hT {ψ | ⟪Ω, ψ⟫_ℂ = 0}
      (fun v hv hall => by
        have := hall v hv
        simpa using this) m
      (fun ψ hψ => hdec ψ hψ) v lam hv0 hvΩ hv
    exact (le_abs_self _).trans this

end Transfer

/-! ## The constant of Theorem 66: `m_* = 16 ϖ / (625 e² ℓ)` -/

/-- `q_n = (2 + 1/n)^4`, the number of cubes a move can read, per `n⁴`. -/
noncomputable def qn (n : ℝ) : ℝ := (2 + 1 / n) ^ 4

theorem qn_bounds {n : ℝ} (hn : 2 ≤ n) : 16 < qn n ∧ qn n ≤ 625 / 16 := by
  have hn0 : 0 < n := by linarith
  have h1 : 0 < 1 / n := by positivity
  have h2 : 1 / n ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn
  unfold qn
  constructor
  · have : (2 : ℝ) < 2 + 1 / n := by linarith
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ < (2 + 1 / n) ^ 4 := pow_lt_pow_left₀ this (by norm_num) (by norm_num)
  · calc (2 + 1 / n) ^ 4 ≤ (5 / 2 : ℝ) ^ 4 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 4
      _ = 625 / 16 := by norm_num

/-- The per-step lattice gap of Corollary 65 is `m_n = ϖ / (e² q_n n) ≥ 16 ϖ / (625 e² n)`. -/
theorem lattice_rate_ge {ϖ n : ℝ} (hϖ : 0 ≤ ϖ) (hn : 2 ≤ n) :
    16 * ϖ / (625 * Real.exp 2 * n) ≤ ϖ / (Real.exp 2 * qn n * n) := by
  have hn0 : 0 < n := by linarith
  have hq := qn_bounds hn
  have he := Real.exp_pos 2
  have hqpos : 0 < qn n := by linarith [hq.1]
  rw [div_le_div_iff₀ (by positivity) (mul_pos (mul_pos he hqpos) hn0)]
  have hq16 : qn n * 16 ≤ 625 := by linarith [hq.2]
  have h1 := mul_le_mul_of_nonneg_left hq16 (le_of_lt (mul_pos he hn0))
  have key : Real.exp 2 * qn n * n * 16 ≤ 625 * Real.exp 2 * n := by linarith
  have := mul_le_mul_of_nonneg_left key hϖ
  linarith

/-- **Physical rate.** With `n a ≤ ℓ` (cube of physical side at most `ℓ`) and `t = τ / a`
lattice steps, `m_n · t ≥ m_* τ` with `m_* = 16 ϖ / (625 e² ℓ)`. -/
theorem physical_rate_le {ϖ n a ℓ τ : ℝ} (hϖ : 0 ≤ ϖ) (hn : 2 ≤ n) (ha : 0 < a)
    (hna : n * a ≤ ℓ) (hτ : 0 ≤ τ) :
    16 * ϖ / (625 * Real.exp 2 * ℓ) * τ ≤ ϖ / (Real.exp 2 * qn n * n) * (τ / a) := by
  have hn0 : 0 < n := by linarith
  have hl : 0 < ℓ := lt_of_lt_of_le (mul_pos hn0 ha) hna
  have hq := qn_bounds hn
  have he := Real.exp_pos 2
  have hqpos : 0 < qn n := by linarith
  rw [div_mul_eq_mul_div, div_mul_div_comm]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have key : Real.exp 2 * qn n * n * a * 16 ≤ 625 * Real.exp 2 * ℓ := by
    have : qn n * (n * a) * 16 ≤ 625 * ℓ := by nlinarith
    nlinarith
  have hϖτ : 0 ≤ ϖ * τ := mul_nonneg hϖ hτ
  nlinarith

section Assembly

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- **Lattice-to-physical step of Theorem 66 (finite-dimensional form).**  Let `T` be a
symmetric transfer matrix with `T Ω = Ω` and nonnegative spectrum on `Ω^⊥`.  Suppose the
two-point functions of a spanning family decay at the per-step rate of Corollary 65,
`Re⟪ψ, T^k ψ⟫ ≤ (A_ψ + B_ψ k) e^{-m_n k}`, `m_n = ϖ/(e² q_n n)` — in the paper this is the
output of Theorem 64 transported to `T` by reflection positivity; here it is a hypothesis.
If the cube has `n a ≤ ℓ` (`a` the lattice spacing), then for every `ψ ⊥ Ω` and every number
of steps `t`, `Re⟪ψ, T^t ψ⟫ ≤ e^{-m_* t a} ‖ψ‖²`, `m_* = 16ϖ/(625 e² ℓ)`, i.e. decay at
the physical rate `m_*` in the physical time `τ = t a`, uniformly in `a`. -/
theorem physical_decay_of_lattice_decay {T : E →ₗ[ℂ] E} (hT : T.IsSymmetric) {Ω : E}
    (hΩ : T Ω = Ω)
    (hpos : ∀ (v : E) (lam : ℝ), v ≠ 0 → ⟪Ω, v⟫_ℂ = 0 → T v = (lam : ℂ) • v → 0 ≤ lam)
    {ϖ n a ℓ : ℝ} (hϖ : 0 ≤ ϖ) (hn : 2 ≤ n) (ha : 0 < a) (hna : n * a ≤ ℓ)
    (S : Set E) (hspan : ∀ v : E, ⟪Ω, v⟫_ℂ = 0 → (∀ ψ ∈ S, ⟪v, ψ⟫_ℂ = 0) → v = 0)
    (hdec : ∀ ψ ∈ S, ∃ A B : ℝ, ∀ k : ℕ, RCLike.re ⟪ψ, (T ^ k) ψ⟫_ℂ ≤
      (A + B * k) * Real.exp (-(ϖ / (Real.exp 2 * qn n * n) * k)))
    {ψ : E} (hψ : ⟪Ω, ψ⟫_ℂ = 0) (t : ℕ) :
    RCLike.re ⟪ψ, (T ^ t) ψ⟫_ℂ ≤
      Real.exp (-(16 * ϖ / (625 * Real.exp 2 * ℓ) * (t * a))) * ‖ψ‖ ^ 2 := by
  set mn := ϖ / (Real.exp 2 * qn n * n)
  have hspec : ∀ (v : E) (lam : ℝ), v ≠ 0 → ⟪Ω, v⟫_ℂ = 0 → T v = (lam : ℂ) • v →
      0 ≤ lam ∧ lam ≤ Real.exp (-mn) := fun v lam hv0 hvΩ hv =>
    ⟨hpos v lam hv0 hvΩ hv, (le_abs_self _).trans
      (eigen_abs_le_of_decay hT S hspan mn hdec v lam hv0 hvΩ hv)⟩
  have h1 := APEX.YM.transfer_bound hT hΩ hspec hψ t
  rw [← Real.exp_nat_mul] at h1
  refine h1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (by positivity))
  have h2 := physical_rate_le hϖ hn ha hna (mul_nonneg (Nat.cast_nonneg t) ha.le)
  have h3 : (t : ℝ) * a / a = t := by field_simp
  rw [h3] at h2
  have h4 : (t : ℝ) * -mn = -(mn * t) := by ring
  rw [h4]
  linarith

end Assembly

/-! ## Non-vacuity: the hypotheses are satisfiable with `ϖ > 0` -/

section Example

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {ι : Type*} [Fintype ι]

/-- The projection onto the constants, `f ↦ ω(f) 𝟙` (exact resampling of everything). -/
noncomputable def meanProj (one : E) : E →L[ℂ] E := (innerSL ℂ one).smulRight one

lemma meanProj_apply (one f : E) : meanProj one f = ⟪one, f⟫_ℂ • one := rfl

theorem meanProj_projections {one : E} (h1 : ‖one‖ = 1) :
    Projections one (fun _ : ι => meanProj one) where
  norm_one := h1
  symm := fun _ u v => by
    change ⟪meanProj one u, v⟫_ℂ = ⟪u, meanProj one v⟫_ℂ
    rw [meanProj_apply, meanProj_apply, inner_smul_left, inner_smul_right, inner_conj_symm,
      mul_comm]
  idem := fun _ f => by
    rw [meanProj_apply, meanProj_apply, inner_smul_right, inner_self_eq_norm_sq_to_K, h1]
    simp
  fix := fun _ => by
    rw [meanProj_apply, inner_self_eq_norm_sq_to_K, h1]; simp

/-- With `P_x = meanProj` for all `x`, the Poincaré inequality holds with `ϖ = w |X| > 0`. -/
theorem meanProj_poincare {one : E} {w : ℝ} (f : E) :
    (w * Fintype.card ι) * var one f = w * dirichlet (fun _ : ι => meanProj one) f := by
  unfold dirichlet var center
  simp only [meanProj_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

end Example

/-! ## Axiom audit -/

end APEX.YM.AveragedPoincare
