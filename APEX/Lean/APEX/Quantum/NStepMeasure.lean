import APEX.Quantum.VaalerProof
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# `N`-step speed limit for an arbitrary spectral measure, and the equality case (APEX-QI-11)

APEX-QI-10 treats a finite family of energies.  Here the energy is a random variable
`E ≥ 0` on an arbitrary probability space `(Ω, μ)`.  By the spectral theorem (modelling
input) this covers every pure state of every Hamiltonian `H ≥ 0`: discrete, infinite or
continuous spectrum, with `μ` the spectral measure of the state.

* `cert_eq_iff` — for `θ ≥ 0`, `cert N θ = θ` iff `θ = 2πk/N` for some `k < N`.
* `nstep_measure` — if `∫ e^{-i j E τ} dμ = 0` for `1 ≤ j < N` and `E` is integrable, then
  `π (N - 1)/N ≤ τ ∫ E dμ`.
* `nstep_measure_lintegral` — the same with no integrability assumption (`[0, ∞]`-valued mean).
* `nstep_equality` — equality forces `E τ` to take each value `2πk/N`, `k < N`, with
  probability exactly `1/N`: the clock state is the unique optimal energy distribution.
-/

open Real Finset MeasureTheory

namespace APEX.Quantum.NStepMeasure

open APEX.Quantum.VaalerProof

/-! ### The zeros of `θ - cert N θ` -/

theorem cert_lt_of_two_pi_le {N : ℕ} (hN : N ≠ 0) {θ : ℝ} (h : 2 * π ≤ θ) : cert N θ < θ := by
  have hp := cert_periodic N 1 θ
  have h1 := cert_le_all hN (θ := θ - (1 : ℕ) * (2 * π)) (by push_cast; linarith)
  rw [hp] at h1
  push_cast at h1
  linarith [pi_pos]

/-- The certificate touches the diagonal on `[0, ∞)` exactly at the clock nodes. -/
theorem cert_eq_iff {N : ℕ} (hN : N ≠ 0) {θ : ℝ} (h0 : 0 ≤ θ) :
    cert N θ = θ ↔ ∃ k < N, θ = 2 * π * k / N := by
  have hpi := pi_pos
  have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  constructor
  · intro h
    have h1 : θ < 2 * π := by
      by_contra hc
      exact (cert_lt_of_two_pi_le hN (not_lt.1 hc)).ne h
    have hs : Real.sin (N * θ / 2) = 0 := by
      by_contra hc
      exact (cert_lt_offnode hN h0 h1 hc).ne h
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 hs
    have hθ : θ = 2 * π * m / N := by field_simp; linarith
    have hm0 : (0 : ℝ) ≤ m := by
      by_contra hneg
      push Not at hneg
      have : 0 ≤ (N : ℝ) * θ := by positivity
      nlinarith
    have hmN : (m : ℝ) < N := by
      by_contra hge
      push Not at hge
      have : (N : ℝ) * θ < N * (2 * π) := mul_lt_mul_of_pos_left h1 hNr
      nlinarith
    have hm0' : 0 ≤ m := by exact_mod_cast hm0
    lift m to ℕ using hm0'
    exact ⟨m, by exact_mod_cast hmN, by simpa using hθ⟩
  · rintro ⟨k, hk, rfl⟩
    have hk' : (k : ℝ) < N := by exact_mod_cast hk
    have h1 : 2 * π * k / N < 2 * π := by rw [div_lt_iff₀ hNr]; nlinarith
    have hsin : Real.sin (N * (2 * π * k / N) / 2) = 0 := by
      rw [show (N : ℝ) * (2 * π * k / N) / 2 = k * π by field_simp]
      exact Real.sin_nat_mul_pi k
    exact cert_eq_node hN h0 h1 hsin

/-- The Fejér sum at the origin. -/
theorem A_zero (N : ℕ) : A N 0 = (N : ℝ) ^ 2 := by
  induction N with
  | zero => simp [A]
  | succ n ih => rw [A_succ, ih]; simp [D]; ring

/-- `A N` separates the clock nodes. -/
theorem A_node {N : ℕ} (hN : N ≠ 0) {k r : ℕ} (hk : k < N) (hr : r < N) :
    A N (2 * π * k / N - 2 * π * r / N) = if k = r then (N : ℝ) ^ 2 else 0 := by
  have hpi := pi_pos
  have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  split_ifs with h
  · rw [h, sub_self, A_zero]
  · have hAm := A_mul N (2 * π * k / N - 2 * π * r / N)
    rw [cos_N_sub_node hN, show (N : ℝ) * (2 * π * k / N) = k * (2 * π) by field_simp,
      Real.cos_nat_mul_two_pi, sub_self] at hAm
    have hk' : (k : ℝ) < N := by exact_mod_cast hk
    have hr' : (r : ℝ) < N := by exact_mod_cast hr
    have b1 : 2 * π * k / N < 2 * π := by rw [div_lt_iff₀ hNr]; nlinarith
    have b2 : 2 * π * r / N < 2 * π := by rw [div_lt_iff₀ hNr]; nlinarith
    have b3 : 0 ≤ 2 * π * k / N := by positivity
    have b4 : 0 ≤ 2 * π * r / N := by positivity
    rcases mul_eq_zero.1 hAm with h' | h'
    · exact h'
    · exfalso
      have hz := (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) (by linarith)).1
        (by linarith : Real.cos (2 * π * k / N - 2 * π * r / N) = 1)
      apply h
      have : (k : ℝ) = r := by
        have h3 : (2 * π / N) * ((k : ℝ) - r) = 0 := by rw [← hz]; ring
        rcases mul_eq_zero.1 h3 with h4 | h4
        · exact absurd h4 (by positivity)
        · linarith
      exact_mod_cast this

/-! ### Integrals of the certificate -/

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {θ : Ω → ℝ}

theorem integrable_cos (hθ : AEMeasurable θ μ) (c d : ℝ) :
    Integrable (fun ω => Real.cos (c * θ ω + d)) μ :=
  Integrable.of_bound
    (Real.measurable_cos.comp_aemeasurable ((hθ.const_mul c).add_const d)).aestronglyMeasurable
    1 (.of_forall fun ω => by simpa using Real.abs_cos_le_one _)

theorem integrable_sin (hθ : AEMeasurable θ μ) (c : ℝ) :
    Integrable (fun ω => Real.sin (c * θ ω)) μ :=
  Integrable.of_bound
    (Real.measurable_sin.comp_aemeasurable (hθ.const_mul c)).aestronglyMeasurable
    1 (.of_forall fun ω => by simpa using Real.abs_sin_le_one _)

theorem integrable_cos_sub (hθ : AEMeasurable θ μ) (c x : ℝ) :
    Integrable (fun ω => Real.cos (c * (θ ω - x))) μ := by
  have h := integrable_cos hθ c (-(c * x))
  have e : (fun ω => Real.cos (c * (θ ω - x))) = fun ω => Real.cos (c * θ ω + -(c * x)) := by
    funext ω; congr 1; ring
  rwa [e]

theorem integrable_A_sum (hθ : AEMeasurable θ μ) (n : ℕ) (x : ℝ) :
    Integrable (fun ω => ∑ j ∈ range n,
      ((n : ℝ) - (j + 1)) * Real.cos ((j + 1 : ℝ) * (θ ω - x))) μ :=
  integrable_finsetSum (range n)
    (f := fun j ω => ((n : ℝ) - (j + 1)) * Real.cos ((j + 1 : ℝ) * (θ ω - x)))
    fun j _ => (integrable_cos_sub hθ (j + 1 : ℝ) x).const_mul _

theorem integrable_A (hθ : AEMeasurable θ μ) (n : ℕ) (x : ℝ) :
    Integrable (fun ω => A n (θ ω - x)) μ :=
  Integrable.add (f := fun _ => (n : ℝ)) (integrable_const (n : ℝ))
    ((integrable_A_sum hθ n x).const_mul 2)

theorem integrable_S (hθ : AEMeasurable θ μ) (n : ℕ) : Integrable (fun ω => S n (θ ω)) μ := by
  exact integrable_finsetSum (range n) (f := fun j ω => Real.sin ((j + 1 : ℝ) * θ ω))
    fun j _ => integrable_sin hθ _

theorem integrable_cert (hθ : AEMeasurable θ μ) (N : ℕ) :
    Integrable (fun ω => cert N (θ ω)) μ := by
  exact ((integrable_finsetSum (range N)
    (f := fun k ω => 2 * π * k / N * A N (θ ω - 2 * π * k / N)) fun k _ =>
      (integrable_A hθ N _).const_mul _).const_mul (1 / (N : ℝ) ^ 2)).sub
    ((integrable_S hθ (N - 1)).const_mul (2 / (N : ℝ)))

/-- Under vanishing Fourier moments every translate of the Fejér sum has mean `N`. -/
theorem integral_A (hθ : AEMeasurable θ μ) {N : ℕ}
    (hcos : ∀ j : ℕ, 1 ≤ j → j < N → ∫ ω, Real.cos (j * θ ω) ∂μ = 0)
    (hsin : ∀ j : ℕ, 1 ≤ j → j < N → ∫ ω, Real.sin (j * θ ω) ∂μ = 0) (x : ℝ) :
    ∫ ω, A N (θ ω - x) ∂μ = N := by
  have h1 : ∫ ω, A N (θ ω - x) ∂μ = N + 2 * ∑ j ∈ range N,
      ∫ ω, ((N : ℝ) - (j + 1)) * Real.cos ((j + 1 : ℝ) * (θ ω - x)) ∂μ := by
    have e := integral_add (μ := μ) (f := fun _ => (N : ℝ)) (integrable_const (N : ℝ))
      ((integrable_A_sum hθ N x).const_mul 2)
    rw [integral_const_mul, integral_finsetSum (range N)
      (f := fun j ω => ((N : ℝ) - (j + 1)) * Real.cos ((j + 1 : ℝ) * (θ ω - x)))
      fun j _ => (integrable_cos_sub hθ (j + 1 : ℝ) x).const_mul _] at e
    simpa [A] using e
  rw [h1, sum_eq_zero fun j hj => ?_]
  · simp
  rw [integral_const_mul]
  rcases lt_or_ge (j + 1) N with h | h
  · have e : ∀ ω, Real.cos ((j + 1 : ℝ) * (θ ω - x)) =
        Real.cos ((j + 1 : ℝ) * x) * Real.cos ((j + 1 : ℕ) * θ ω) +
          Real.sin ((j + 1 : ℝ) * x) * Real.sin ((j + 1 : ℕ) * θ ω) := fun ω => by
      rw [mul_sub, Real.cos_sub]; push_cast; ring
    have i1 : Integrable (fun ω => Real.cos ((j + 1 : ℕ) * θ ω)) μ := by
      simpa using integrable_cos hθ ((j + 1 : ℕ) : ℝ) 0
    simp_rw [e]
    rw [integral_add (i1.const_mul _) ((integrable_sin hθ _).const_mul _),
      integral_const_mul, integral_const_mul, hcos _ (by omega) h, hsin _ (by omega) h]
    ring
  · have hj' := mem_range.1 hj
    have : j + 1 = N := by omega
    rw [← this]; push_cast; ring

/-- Under vanishing Fourier moments the certificate has mean `π (N - 1)/N`. -/
theorem integral_cert (hθ : AEMeasurable θ μ) {N : ℕ} (hN : N ≠ 0)
    (hcos : ∀ j : ℕ, 1 ≤ j → j < N → ∫ ω, Real.cos (j * θ ω) ∂μ = 0)
    (hsin : ∀ j : ℕ, 1 ≤ j → j < N → ∫ ω, Real.sin (j * θ ω) ∂μ = 0) :
    ∫ ω, cert N (θ ω) ∂μ = π * ((N : ℝ) - 1) / N := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  have hS : ∫ ω, S (N - 1) (θ ω) ∂μ = 0 := by
    unfold S
    rw [integral_finsetSum _ fun j _ => integrable_sin hθ _]
    refine sum_eq_zero fun j hj => ?_
    have hj' := mem_range.1 hj
    simpa using hsin (j + 1) (by omega) (by omega)
  have hi : ∀ k ∈ range N, Integrable
      (fun ω => 2 * π * k / N * A N (θ ω - 2 * π * k / N)) μ :=
    fun k _ => (integrable_A hθ N _).const_mul _
  unfold cert
  rw [integral_sub ((integrable_finsetSum _ hi).const_mul _) ((integrable_S hθ _).const_mul _),
    integral_const_mul, integral_const_mul, hS, integral_finsetSum _ hi]
  simp_rw [integral_const_mul, integral_A hθ hcos hsin]
  rw [← sum_mul, nodes_sum hN]
  field_simp
  ring

/-! ### The speed limit and its equality case -/

variable {E : Ω → ℝ} {τ : ℝ}

/-- The complex orthogonality conditions split into cosine and sine moments. -/
theorem moments_of_orth (hE : AEMeasurable E μ) {j : ℕ}
    (h : ∫ ω, Complex.exp (((-(j * (E ω * τ)) : ℝ) : ℂ) * Complex.I) ∂μ = 0) :
    ∫ ω, Real.cos (j * (E ω * τ)) ∂μ = 0 ∧ ∫ ω, Real.sin (j * (E ω * τ)) ∂μ = 0 := by
  have hm : AEMeasurable (fun ω => ((-(j * (E ω * τ)) : ℝ) : ℂ) * Complex.I) μ :=
    (Complex.measurable_ofReal.comp_aemeasurable
      ((hE.mul_const τ).const_mul (j : ℝ)).neg).mul_const _
  have hi : Integrable
      (fun ω => Complex.exp (((-(j * (E ω * τ)) : ℝ) : ℂ) * Complex.I)) μ :=
    Integrable.of_bound (Complex.measurable_exp.comp_aemeasurable hm).aestronglyMeasurable 1
      (.of_forall fun ω => (Complex.norm_exp_ofReal_mul_I _).le)
  constructor
  · have := integral_re hi
    rw [h] at this
    simpa only [RCLike.re_eq_complex_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg,
      Complex.zero_re] using this
  · have := integral_im hi
    rw [h] at this
    simpa only [RCLike.im_eq_complex_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg,
      Complex.zero_im, integral_neg, neg_eq_zero] using this

/-- **`N`-step speed limit for an arbitrary spectral measure** (`ħ = 1`).
`E ≥ 0` is the energy as a random variable under the spectral measure `μ` of the state. -/
theorem nstep_measure {N : ℕ} (hN : N ≠ 0) (hτ : 0 ≤ τ) (hE0 : ∀ᵐ ω ∂μ, 0 ≤ E ω)
    (hE : Integrable E μ)
    (horth : ∀ j : ℕ, 1 ≤ j → j < N →
      ∫ ω, Complex.exp (((-(j * (E ω * τ)) : ℝ) : ℂ) * Complex.I) ∂μ = 0) :
    π * ((N : ℝ) - 1) / N ≤ τ * ∫ ω, E ω ∂μ := by
  have hθ : AEMeasurable (fun ω => E ω * τ) μ := hE.aemeasurable.mul_const τ
  rw [← integral_cert hθ hN (fun j h1 h2 => (moments_of_orth hE.aemeasurable (horth j h1 h2)).1)
    (fun j h1 h2 => (moments_of_orth hE.aemeasurable (horth j h1 h2)).2), mul_comm τ,
    ← integral_mul_const]
  exact integral_mono_ae (integrable_cert hθ N) (hE.mul_const τ)
    (hE0.mono fun ω h => cert_le_all hN (mul_nonneg h hτ))

/-- The same bound without integrability: the mean is taken in `[0, ∞]`. -/
theorem nstep_measure_lintegral {N : ℕ} (hN : N ≠ 0) (hτ : 0 ≤ τ)
    (hE0 : ∀ᵐ ω ∂μ, 0 ≤ E ω) (hE : AEMeasurable E μ)
    (horth : ∀ j : ℕ, 1 ≤ j → j < N →
      ∫ ω, Complex.exp (((-(j * (E ω * τ)) : ℝ) : ℂ) * Complex.I) ∂μ = 0) :
    ENNReal.ofReal (π * ((N : ℝ) - 1) / N) ≤ ∫⁻ ω, ENNReal.ofReal (τ * E ω) ∂μ := by
  have h0 : 0 ≤ᵐ[μ] fun ω => τ * E ω := hE0.mono fun ω h => mul_nonneg hτ h
  have hm : AEMeasurable (fun ω => E ω * τ) μ := hE.mul_const τ
  by_cases hi : Integrable (fun ω => τ * E ω) μ
  · rw [← ofReal_integral_eq_lintegral_ofReal hi h0]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← integral_cert hm hN (fun j h1 h2 => (moments_of_orth hE (horth j h1 h2)).1)
      (fun j h1 h2 => (moments_of_orth hE (horth j h1 h2)).2)]
    refine integral_mono_ae (integrable_cert hm N) hi (hE0.mono fun ω h => ?_)
    have := cert_le_all hN (mul_nonneg h hτ)
    simpa only [mul_comm τ] using this
  · have : ∫⁻ ω, ENNReal.ofReal (τ * E ω) ∂μ = ⊤ := by
      by_contra hne
      exact hi ((lintegral_ofReal_ne_top_iff_integrable
        (hE.const_mul τ).aestronglyMeasurable h0).1 hne)
    rw [this]; exact le_top

/-- **Uniqueness of the clock state.** If the bound is attained, `E τ` lies on the nodes
`2πk/N`, `k < N`, almost surely, and takes each of them with probability `1/N`. -/
theorem nstep_equality {N : ℕ} (hN : N ≠ 0) (hτ : 0 ≤ τ) (hE0 : ∀ᵐ ω ∂μ, 0 ≤ E ω)
    (hE : Integrable E μ)
    (horth : ∀ j : ℕ, 1 ≤ j → j < N →
      ∫ ω, Complex.exp (((-(j * (E ω * τ)) : ℝ) : ℂ) * Complex.I) ∂μ = 0)
    (heq : τ * ∫ ω, E ω ∂μ = π * ((N : ℝ) - 1) / N) :
    (∀ᵐ ω ∂μ, ∃ k < N, E ω * τ = 2 * π * k / N) ∧
      ∀ r < N, μ.real {ω | E ω * τ = 2 * π * r / N} = 1 / N := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  have hθ : AEMeasurable (fun ω => E ω * τ) μ := hE.aemeasurable.mul_const τ
  have hc := fun j h1 h2 => (moments_of_orth hE.aemeasurable (horth j h1 h2)).1
  have hs := fun j h1 h2 => (moments_of_orth hE.aemeasurable (horth j h1 h2)).2
  have hnode : ∀ᵐ ω ∂μ, ∃ k < N, E ω * τ = 2 * π * k / N := by
    have h1 : ∫ ω, cert N (E ω * τ) ∂μ = ∫ ω, E ω * τ ∂μ := by
      rw [integral_cert hθ hN hc hs, integral_mul_const, ← heq, mul_comm]
    have h2 := (integral_eq_iff_of_ae_le (integrable_cert hθ N) (hE.mul_const τ)
      (hE0.mono fun ω h => cert_le_all hN (mul_nonneg h hτ))).1 h1
    filter_upwards [h2, hE0] with ω h h0
    exact (cert_eq_iff hN (mul_nonneg h0 hτ)).1 h
  refine ⟨hnode, fun r hr => ?_⟩
  have hms : NullMeasurableSet {ω | E ω * τ = 2 * π * r / N} μ :=
    hθ.nullMeasurableSet_preimage (measurableSet_singleton (2 * π * r / N))
  have hA := integral_A hθ hc hs (2 * π * r / N)
  have hind : (fun ω => A N (E ω * τ - 2 * π * r / N)) =ᵐ[μ]
      Set.indicator {ω | E ω * τ = 2 * π * r / N} fun _ => (N : ℝ) ^ 2 := by
    filter_upwards [hnode] with ω ⟨k, hk, h⟩
    by_cases hkr : k = r
    · have hmem : ω ∈ {ω | E ω * τ = 2 * π * r / N} := by simpa [hkr] using h
      rw [Set.indicator_of_mem hmem, h, A_node hN hk hr, ite_eq_left hkr]
    · have hz := A_node hN hk hr
      rw [ite_eq_right hkr] at hz
      have hmem : ω ∉ {ω | E ω * τ = 2 * π * r / N} := by
        intro hc'
        have hc'' : E ω * τ = 2 * π * r / N := hc'
        rw [← h, hc'', sub_self, A_zero] at hz
        exact pow_ne_zero 2 hNr hz
      rw [Set.indicator_of_notMem hmem, h, hz]
  rw [integral_congr_ae hind, integral_indicator₀ hms, setIntegral_const, smul_eq_mul] at hA
  rw [eq_div_iff hNr]
  have : (μ.real {ω | E ω * τ = 2 * π * r / N} * N) * N = 1 * N := by linear_combination hA
  exact mul_right_cancel₀ hNr this

end APEX.Quantum.NStepMeasure
