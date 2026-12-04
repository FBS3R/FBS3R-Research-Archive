import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import APEX.Archive.W087
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# FBS3R-W091#2 — Prop. 14.3 (no-go: topology from integrated time traces), exact

Paper: *Geometry of Light on the Round Three-Sphere …* (2026-10-13), Prop. 14.3 and Eq. (107).

## Model inputs (stated, not derived)
* `S3int`: the round volume integral on the unit `S³ ⊂ ℂ²` is taken in Hopf coordinates
  `(η, ξ₁, ξ₂) ↦ (cos η e^{iξ₁}, sin η e^{iξ₂})`, `η ∈ [0, π/2]`, `ξ_j ∈ [0, 2π]`, with volume
  element `sin η cos η dη dξ₁ dξ₂` (round metric `dη² + cos²η dξ₁² + sin²η dξ₂²`).  Sanity checks
  proved: `hopfPt_mem` (lands on `S³`), `hopfPt_surj` (onto `S³`), `S3int_one` (`Vol = 2π²`),
  `hopfR_partials` + `hopf_gram` (the coordinate tangent vectors have Gram matrix
  `diag(1, cos²η, sin²η)`, determinant `(sin η cos η)²`, i.e. the volume element is the
  Riemannian one).  Only the area formula linking this to the surface measure is not formalised.
* The curl shell of `pX` is computed in the left-invariant frame model of `APEX.Archive.W087`.
* "Time traces of the single-shell construction" are modelled as arbitrary functions of the
  pair (shell index `m`, integrated intensity) — this is exactly the dependence used by the
  paper's proof (energy/helicity/viscous traces are `e^{−2νκ_m t}`-multiples of `∫|p|²`).

## Proved (no sorry, standard axioms)
* `integral_exp_int`, `parseval` (finite Fourier Parseval on `[0,2π]`), `integral_cos_pow_mul_sin`,
  `B_eq` (`∫₀^{π/2} cos^{2a+1} sin^{2b+1} = a! b!/(2(a+b+1)!)`).
* `moment_identity` — **Eq. (107) in full generality**:
  `∫_{S³} |Σ_k c_k z₁^{m−k} z₂^k|² dV = 2π²/(m+1) Σ_k |c_k|²/C(m,k)`.
* `intensity_p`, `intensity_q`: both integrals equal `2π²/(m+1)`.
* `same_shell`: `curl(pX) = (m+2) pX`, `curl(qX) = (m+2) qX` (via W087).
* `pz_eq_zero_iff`, `qz_eq_zero_iff`: nodal sets `{z₁ = 0}` vs `{z₁ = 0} ∪ {z₂ = 0}`.
* `divisors_not_equivalent`: no linear substitution `A` and constant `λ` with `q = λ p∘A`
  (root multiplicities `(m)` vs `(m−1,1)` are inequivalent under every Möbius map of `CP¹`).
* `no_go_topology`: the packaged Prop. 14.3 for every `m ≥ 2`.
-/

namespace APEX.Archive.W091

open Real intervalIntegral Complex
open scoped ComplexConjugate

/-- `∫₀^{2π} e^{i n ξ} dξ = 2π δ_{n0}` for `n ∈ ℤ`. -/
theorem integral_exp_int (n : ℤ) :
    (∫ x in (0:ℝ)..2 * π, Complex.exp ((n : ℂ) * I * x)) = if n = 0 then 2 * π else 0 := by
  split_ifs with hn
  · subst hn; simp
  · have hc : (n : ℂ) * I ≠ 0 := mul_ne_zero (by exact_mod_cast hn) I_ne_zero
    rw [integral_exp_mul_complex hc]
    have : Complex.exp ((n : ℂ) * I * ((2 * π : ℝ) : ℂ)) = 1 := by
      rw [← exp_int_mul_two_pi_mul_I n]; congr 1; push_cast; ring
    rw [this]; simp

/-- `∫₀^{π/2} cos^n η sin η dη = 1/(n+1)`. -/
theorem integral_cos_pow_mul_sin (n : ℕ) :
    (∫ x in (0:ℝ)..π / 2, Real.cos x ^ n * Real.sin x) = 1 / (n + 1) := by
  have hd : ∀ x ∈ Set.uIcc (0:ℝ) (π / 2),
      HasDerivAt (fun y => -(Real.cos y ^ (n + 1)) / (n + 1)) (Real.cos x ^ n * Real.sin x) x := by
    intro x _
    have h := ((Real.hasDerivAt_cos x).pow (n + 1)).neg.div_const ((n : ℝ) + 1)
    convert h using 1
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    push_cast; ring
  rw [integral_eq_sub_of_hasDerivAt hd (by apply Continuous.intervalIntegrable; fun_prop)]
  have : (n : ℝ) + 1 ≠ 0 := by positivity
  simp
  field_simp

/-- The Beta-type integral `B(a,b) = ∫₀^{π/2} cos^{2a+1} η sin^{2b+1} η dη`. -/
noncomputable def B (a b : ℕ) : ℝ := ∫ x in (0:ℝ)..π / 2, Real.cos x ^ (2 * a + 1) * Real.sin x ^ (2 * b + 1)

lemma B_zero (a : ℕ) : B a 0 = 1 / (2 * a + 2) := by
  have := integral_cos_pow_mul_sin (2 * a + 1)
  simp only [B, mul_zero, zero_add, pow_one]
  rw [this]; push_cast; ring_nf

lemma B_succ (a b : ℕ) : B a (b + 1) = B a b - B (a + 1) b := by
  simp only [B]
  rw [← integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  congr 1; funext x
  have h := Real.sin_sq_add_cos_sq x
  have e1 : Real.sin x ^ (2 * (b + 1) + 1) = Real.sin x ^ (2 * b + 1) * Real.sin x ^ 2 := by ring
  have e2 : Real.cos x ^ (2 * (a + 1) + 1) = Real.cos x ^ (2 * a + 1) * Real.cos x ^ 2 := by ring
  rw [e1, e2]
  linear_combination (Real.cos x ^ (2 * a + 1) * Real.sin x ^ (2 * b + 1)) * h

/-- **Beta integral** `∫₀^{π/2} cos^{2a+1} sin^{2b+1} = a! b! / (2 (a+b+1)!)`. -/
theorem B_eq (b : ℕ) : ∀ a : ℕ, B a b = (a.factorial * b.factorial : ℝ) / (2 * (a + b + 1).factorial) := by
  induction b with
  | zero =>
    intro a; rw [B_zero]
    simp only [Nat.factorial_zero, Nat.cast_one, mul_one, add_zero, Nat.factorial_succ]
    push_cast
    have : (a.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  | succ b ih =>
    intro a
    rw [B_succ, ih, ih]
    have e1 : a + 1 + b + 1 = (a + b + 1) + 1 := by ring
    have e2 : a + (b + 1) + 1 = (a + b + 1) + 1 := by ring
    rw [e1, e2, Nat.factorial_succ (a + b + 1), Nat.factorial_succ a, Nat.factorial_succ b]
    have : ((a + b + 1).factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring

/-- `|e^{iθ}|² = 1` in the form used below. -/
lemma normSq_exp_ofReal_mul_I (θ : ℝ) : Complex.normSq (Complex.exp (θ * I)) = 1 := by
  rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; norm_num

/-- Pointwise product of two Fourier terms. -/
lemma term_mul_conj (u v : ℂ) (k l : ℕ) (x : ℝ) :
    u * Complex.exp ((k : ℂ) * I * x) * conj (v * Complex.exp ((l : ℂ) * I * x)) =
      u * conj v * Complex.exp ((((k : ℤ) - l : ℤ) : ℂ) * I * x) := by
  rw [map_mul, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_natCast]
  rw [mul_mul_mul_comm, ← Complex.exp_add]
  congr 2; push_cast; ring

/-- **Parseval on the circle** for a finite Fourier sum:
`∫₀^{2π} |Σ_{k<N} u_k e^{ikx}|² dx = 2π Σ_{k<N} |u_k|²`. -/
theorem parseval (N : ℕ) (u : ℕ → ℂ) :
    (∫ x in (0:ℝ)..2 * π, Complex.normSq (∑ k ∈ Finset.range N, u k * Complex.exp ((k : ℂ) * I * x)))
      = 2 * π * ∑ k ∈ Finset.range N, Complex.normSq (u k) := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  have hpt : ∀ x : ℝ, ((Complex.normSq (∑ k ∈ Finset.range N, u k * Complex.exp ((k : ℂ) * I * x)) : ℝ) : ℂ)
      = ∑ k ∈ Finset.range N, ∑ l ∈ Finset.range N,
          u k * conj (u l) * Complex.exp ((((k : ℤ) - l : ℤ) : ℂ) * I * x) := by
    intro x
    rw [← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    exact term_mul_conj _ _ _ _ _
  simp_rw [hpt]
  rw [intervalIntegral.integral_finsetSum (fun k _ => by
    apply Continuous.intervalIntegrable; fun_prop)]
  have hin : ∀ k ∈ Finset.range N, (∫ x in (0:ℝ)..2 * π, ∑ l ∈ Finset.range N,
      u k * conj (u l) * Complex.exp ((((k : ℤ) - l : ℤ) : ℂ) * I * x))
      = u k * conj (u k) * (2 * π) := by
    intro k hk
    rw [intervalIntegral.integral_finsetSum (fun l _ => by
      apply Continuous.intervalIntegrable; fun_prop)]
    simp only [intervalIntegral.integral_const_mul, integral_exp_int, sub_eq_zero, Nat.cast_inj]
    rw [Finset.sum_eq_single k (fun l _ hl => by simp [Ne.symm hl]) (fun h => absurd hk h)]
    simp
  rw [Finset.sum_congr rfl hin]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.mul_conj]; ring

/-! ## Hopf coordinates and the round volume integral on `S³ ⊂ ℂ²` -/

/-- Hopf coordinates `(η, ξ₁, ξ₂) ↦ (cos η e^{iξ₁}, sin η e^{iξ₂}) ∈ S³ ⊂ ℂ²`. -/
noncomputable def hopfPt (η ξ₁ ξ₂ : ℝ) : ℂ × ℂ :=
  ((Real.cos η : ℂ) * Complex.exp (ξ₁ * I), (Real.sin η : ℂ) * Complex.exp (ξ₂ * I))

/-- Hopf coordinates land on the unit sphere `|z₁|² + |z₂|² = 1`. -/
theorem hopfPt_mem (η ξ₁ ξ₂ : ℝ) :
    Complex.normSq (hopfPt η ξ₁ ξ₂).1 + Complex.normSq (hopfPt η ξ₁ ξ₂).2 = 1 := by
  simp only [hopfPt, Complex.normSq_mul, normSq_exp_ofReal_mul_I, Complex.normSq_ofReal, mul_one]
  nlinarith [Real.sin_sq_add_cos_sq η]

/-- Every point of the unit sphere `S³ ⊂ ℂ²` has Hopf coordinates with `η ∈ [0, π/2]`. -/
theorem hopfPt_surj (z : ℂ × ℂ) (hz : Complex.normSq z.1 + Complex.normSq z.2 = 1) :
    ∃ η ∈ Set.Icc (0:ℝ) (π / 2), ∃ ξ₁ ξ₂ : ℝ, hopfPt η ξ₁ ξ₂ = z := by
  have h1 : ‖z.1‖ ≤ 1 := by
    have : ‖z.1‖ ^ 2 ≤ 1 := by
      rw [← Complex.normSq_eq_norm_sq]; linarith [Complex.normSq_nonneg z.2]
    nlinarith [norm_nonneg z.1]
  refine ⟨Real.arccos ‖z.1‖, ⟨Real.arccos_nonneg _, ?_⟩, Complex.arg z.1, Complex.arg z.2, ?_⟩
  · rw [Real.arccos_le_pi_div_two]; exact norm_nonneg _
  have hc : Real.cos (Real.arccos ‖z.1‖) = ‖z.1‖ :=
    Real.cos_arccos (by linarith [norm_nonneg z.1]) h1
  have hs : Real.sin (Real.arccos ‖z.1‖) = ‖z.2‖ := by
    rw [Real.sin_arccos]
    have e : 1 - ‖z.1‖ ^ 2 = ‖z.2‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]; linarith
    rw [e, Real.sqrt_sq (norm_nonneg _)]
  ext1
  · simp only [hopfPt, hc]; exact Complex.norm_mul_exp_arg_mul_I z.1
  · simp only [hopfPt, hs]; exact Complex.norm_mul_exp_arg_mul_I z.2

/-- Hopf coordinates as a map to `ℝ⁴` (`z₁ = x₀ + i x₁`, `z₂ = x₂ + i x₃`). -/
noncomputable def hopfR (η ξ₁ ξ₂ : ℝ) : Fin 4 → ℝ :=
  ![Real.cos η * Real.cos ξ₁, Real.cos η * Real.sin ξ₁, Real.sin η * Real.cos ξ₂,
    Real.sin η * Real.sin ξ₂]

/-- The three coordinate tangent vectors. -/
noncomputable def tη (η ξ₁ ξ₂ : ℝ) : Fin 4 → ℝ :=
  ![-Real.sin η * Real.cos ξ₁, -Real.sin η * Real.sin ξ₁, Real.cos η * Real.cos ξ₂,
    Real.cos η * Real.sin ξ₂]
noncomputable def tξ₁ (η ξ₁ : ℝ) : Fin 4 → ℝ := ![-Real.cos η * Real.sin ξ₁, Real.cos η * Real.cos ξ₁, 0, 0]
noncomputable def tξ₂ (η ξ₂ : ℝ) : Fin 4 → ℝ := ![0, 0, -Real.sin η * Real.sin ξ₂, Real.sin η * Real.cos ξ₂]

theorem hopfR_partials (η ξ₁ ξ₂ : ℝ) :
    HasDerivAt (fun t => hopfR t ξ₁ ξ₂) (tη η ξ₁ ξ₂) η ∧
    HasDerivAt (fun t => hopfR η t ξ₂) (tξ₁ η ξ₁) ξ₁ ∧
    HasDerivAt (fun t => hopfR η ξ₁ t) (tξ₂ η ξ₂) ξ₂ := by
  have c1 : ∀ (a x : ℝ), HasDerivAt (fun t => Real.cos t * a) (-Real.sin x * a) x :=
    fun a x => (Real.hasDerivAt_cos x).mul_const a
  have s1 : ∀ (a x : ℝ), HasDerivAt (fun t => Real.sin t * a) (Real.cos x * a) x :=
    fun a x => (Real.hasDerivAt_sin x).mul_const a
  have c2 : ∀ (a x : ℝ), HasDerivAt (fun t => a * Real.cos t) (-a * Real.sin x) x := fun a x => by
    have := (Real.hasDerivAt_cos x).const_mul a; rwa [mul_neg, ← neg_mul] at this
  have s2 : ∀ (a x : ℝ), HasDerivAt (fun t => a * Real.sin t) (a * Real.cos x) x :=
    fun a x => (Real.hasDerivAt_sin x).const_mul a
  refine ⟨hasDerivAt_pi.mpr fun i => ?_, hasDerivAt_pi.mpr fun i => ?_,
    hasDerivAt_pi.mpr fun i => ?_⟩
  · fin_cases i
    · exact c1 _ _
    · exact c1 _ _
    · exact s1 _ _
    · exact s1 _ _
  · fin_cases i
    · simpa [hopfR, tξ₁] using c2 (Real.cos η) ξ₁
    · exact s2 _ _
    · simpa [hopfR, tξ₁] using hasDerivAt_const ξ₁ _
    · simpa [hopfR, tξ₁] using hasDerivAt_const ξ₁ _
  · fin_cases i
    · simpa [hopfR, tξ₂] using hasDerivAt_const ξ₂ _
    · simpa [hopfR, tξ₂] using hasDerivAt_const ξ₂ _
    · simpa [hopfR, tξ₂] using c2 (Real.sin η) ξ₂
    · exact s2 _ _

/-- First fundamental form of the Hopf parametrisation of `S³ ⊂ ℝ⁴`: the Gram matrix of the
coordinate tangent vectors is `diag(1, cos²η, sin²η)`; its determinant is `(sin η cos η)²`.
This justifies the volume element `sin η cos η` used in `S3int` (via the area formula, which is
not formalised). -/
theorem hopf_gram (η ξ₁ ξ₂ : ℝ) :
    let v : Fin 3 → Fin 4 → ℝ := ![tη η ξ₁ ξ₂, tξ₁ η ξ₁, tξ₂ η ξ₂]
    (Matrix.of fun i j => ∑ k, v i k * v j k) = Matrix.diagonal ![1, Real.cos η ^ 2, Real.sin η ^ 2] ∧
    (Matrix.of fun i j => ∑ k, v i k * v j k).det = (Real.sin η * Real.cos η) ^ 2 := by
  intro v
  have hg : (Matrix.of fun i j => ∑ k, v i k * v j k) =
      Matrix.diagonal ![1, Real.cos η ^ 2, Real.sin η ^ 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [v, tη, tξ₁, tξ₂, Fin.sum_univ_four, Matrix.diagonal] <;>
      nlinarith [Real.sin_sq_add_cos_sq η, Real.sin_sq_add_cos_sq ξ₁, Real.sin_sq_add_cos_sq ξ₂]
  refine ⟨hg, ?_⟩
  rw [hg, Matrix.det_diagonal, Fin.prod_univ_three]
  simp; ring

/-- **Model input: the round volume integral on the unit `S³`** written in Hopf coordinates,
`∫_{S³} f dV = ∫₀^{π/2} ∫₀^{2π} ∫₀^{2π} f(cos η e^{iξ₁}, sin η e^{iξ₂}) sin η cos η dξ₂ dξ₁ dη`
(the round metric is `dη² + cos²η dξ₁² + sin²η dξ₂²`, volume element `sin η cos η`). -/
noncomputable def S3int (f : ℂ × ℂ → ℝ) : ℝ :=
  ∫ η in (0:ℝ)..π / 2, ∫ ξ₁ in (0:ℝ)..2 * π, ∫ ξ₂ in (0:ℝ)..2 * π,
    f (hopfPt η ξ₁ ξ₂) * (Real.sin η * Real.cos η)

/-- Normalisation check: `Vol(S³) = 2π²`. -/
theorem S3int_one : S3int (fun _ => 1) = 2 * π ^ 2 := by
  simp only [S3int, one_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have h := integral_cos_pow_mul_sin 1
  simp only [pow_one] at h
  rw [show (fun x => Real.sin x * Real.cos x) = fun x => Real.cos x * Real.sin x from
    funext fun x => mul_comm _ _, h]
  norm_num; ring

/-- The binary form `p(z₁,z₂) = Σ_{k=0}^m c_k z₁^{m−k} z₂^k`. -/
noncomputable def binForm (m : ℕ) (c : ℕ → ℂ) (z : ℂ × ℂ) : ℂ :=
  ∑ k ∈ Finset.range (m + 1), c k * z.1 ^ (m - k) * z.2 ^ k

lemma binForm_hopf (m : ℕ) (c : ℕ → ℂ) (η ξ₁ ξ₂ : ℝ) :
    binForm m c (hopfPt η ξ₁ ξ₂) = ∑ k ∈ Finset.range (m + 1),
      (c k * (Real.cos η : ℂ) ^ (m - k) * (Real.sin η : ℂ) ^ k *
        Complex.exp (((((m - k : ℕ) : ℝ) * ξ₁ : ℝ) : ℂ) * I)) * Complex.exp ((k : ℂ) * I * ξ₂) := by
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [hopfPt, mul_pow, ← Complex.exp_nat_mul]
  push_cast
  ring_nf

/-- **Eq. (107), the Hopf-coordinate moment identity**:
`∫_{S³} |Σ_k c_k z₁^{m−k} z₂^k|² dV = 2π²/(m+1) · Σ_k |c_k|² / C(m,k)`. -/
theorem moment_identity (m : ℕ) (c : ℕ → ℂ) :
    S3int (fun z => Complex.normSq (binForm m c z)) =
      2 * π ^ 2 / (m + 1) * ∑ k ∈ Finset.range (m + 1), Complex.normSq (c k) / (m.choose k) := by
  have h1 : ∀ η ξ₁ : ℝ, (∫ ξ₂ in (0:ℝ)..2 * π,
      Complex.normSq (binForm m c (hopfPt η ξ₁ ξ₂)) * (Real.sin η * Real.cos η)) =
      ∑ k ∈ Finset.range (m + 1), (2 * π * Complex.normSq (c k)) *
        (Real.cos η ^ (2 * (m - k) + 1) * Real.sin η ^ (2 * k + 1)) := by
    intro η ξ₁
    simp only [binForm_hopf]
    rw [intervalIntegral.integral_mul_const, parseval, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Complex.normSq_mul, normSq_exp_ofReal_mul_I, Complex.normSq_ofReal, map_pow]
    ring
  simp only [S3int, h1, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun k _ => by
      apply Continuous.intervalIntegrable; fun_prop)]
  simp only [intervalIntegral.integral_const_mul]
  have hB : ∀ k ∈ Finset.range (m + 1),
      (∫ x in (0:ℝ)..π / 2, Real.cos x ^ (2 * (m - k) + 1) * Real.sin x ^ (2 * k + 1)) =
        1 / (2 * (m + 1) * (m.choose k)) := by
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have := B_eq k (m - k)
    simp only [B] at this
    rw [this]
    have e : m - k + k + 1 = m + 1 := by omega
    rw [e, Nat.factorial_succ]
    have hc := Nat.choose_mul_factorial_mul_factorial hkm
    have hc' : ((m.choose k : ℝ) * k.factorial * (m - k).factorial) = m.factorial := by
      exact_mod_cast hc
    have h0 : (m.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hkm).ne'
    have h0' : (m.factorial : ℝ) ≠ 0 := by positivity
    push_cast
    rw [← hc']
    field_simp
  rw [Finset.sum_congr rfl fun k hk => by rw [hB k hk], Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h0 : (m.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hkm).ne'
  field_simp

/-! ## Prop. 14.3: no-go for topology from integrated time traces -/

/-- `p = z₁^m`. -/
noncomputable def pz (m : ℕ) (z : ℂ × ℂ) : ℂ := z.1 ^ m
/-- `q = √m z₁^{m−1} z₂`. -/
noncomputable def qz (m : ℕ) (z : ℂ × ℂ) : ℂ := (Real.sqrt m : ℂ) * z.1 ^ (m - 1) * z.2

lemma pz_eq_binForm (m : ℕ) : pz m = binForm m (fun k => if k = 0 then 1 else 0) := by
  funext z
  rw [binForm, Finset.sum_eq_single 0 (fun k _ hk => by simp [hk]) (by simp)]
  simp [pz]

lemma qz_eq_binForm (m : ℕ) (hm : 1 ≤ m) :
    qz m = binForm m (fun k => if k = 1 then (Real.sqrt m : ℂ) else 0) := by
  funext z
  rw [binForm, Finset.sum_eq_single 1 (fun k _ hk => by simp [hk])
    (fun h => absurd (Finset.mem_range.mpr (by omega)) h)]
  simp [qz]

/-- `∫_{S³} |z₁^m|² dV = 2π²/(m+1)`. -/
theorem intensity_p (m : ℕ) : S3int (fun z => Complex.normSq (pz m z)) = 2 * π ^ 2 / (m + 1) := by
  rw [pz_eq_binForm, moment_identity, Finset.sum_eq_single 0 (fun k _ hk => by simp [hk]) (by simp)]
  simp

/-- `∫_{S³} |√m z₁^{m−1} z₂|² dV = 2π²/(m+1)` (`m ≥ 1`). -/
theorem intensity_q (m : ℕ) (hm : 1 ≤ m) :
    S3int (fun z => Complex.normSq (qz m z)) = 2 * π ^ 2 / (m + 1) := by
  rw [qz_eq_binForm m hm, moment_identity, Finset.sum_eq_single 1 (fun k _ hk => by simp [hk])
    (fun h => absurd (Finset.mem_range.mpr (by omega)) h)]
  have h0 : (m : ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  simp [Complex.normSq_ofReal, Real.mul_self_sqrt (Nat.cast_nonneg m), h0]

/-- The same forms as holomorphic polynomials `P = z₁^m`, `Q = √m z₁^{m−1} z₂ ∈ ℂ[z₁,z₂]`. -/
noncomputable def Ppoly (m : ℕ) : MvPolynomial (Fin 2) ℂ := MvPolynomial.X 0 ^ m
noncomputable def Qpoly (m : ℕ) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.C (Real.sqrt m : ℂ) * MvPolynomial.X 0 ^ (m - 1) * MvPolynomial.X 1

lemma eval_Ppoly (m : ℕ) (z : ℂ × ℂ) : MvPolynomial.eval ![z.1, z.2] (Ppoly m) = pz m z := by
  simp [Ppoly, pz]
lemma eval_Qpoly (m : ℕ) (z : ℂ × ℂ) : MvPolynomial.eval ![z.1, z.2] (Qpoly m) = qz m z := by
  simp [Qpoly, qz]

lemma Ppoly_hom (m : ℕ) : (Ppoly m).IsHomogeneous m := by
  simpa [Ppoly] using MvPolynomial.isHomogeneous_X_pow (R := ℂ) (0 : Fin 2) m
lemma Qpoly_hom (m : ℕ) (hm : 1 ≤ m) : (Qpoly m).IsHomogeneous m := by
  have h := (MvPolynomial.isHomogeneous_C_mul_X_pow (Real.sqrt m : ℂ) (0 : Fin 2) (m - 1)).mul
    (MvPolynomial.isHomogeneous_X ℂ (1 : Fin 2))
  rwa [show m - 1 + 1 = m by omega] at h

open APEX.Archive.W087 in
/-- Both `pX` and `qX` lie in the same signed curl shell: `curl = (m+2)·` (frame model of W087). -/
theorem same_shell (m : ℕ) (hm : 1 ≤ m) :
    curlFrame (lift (Ppoly m) • Xplus) = ((m : ℂ) + 2) • (lift (Ppoly m) • Xplus) ∧
    curlFrame (lift (Qpoly m) • Xplus) = ((m : ℂ) + 2) • (lift (Qpoly m) • Xplus) :=
  ⟨(holomorphic_beltrami _ (Ppoly_hom m)).1, (holomorphic_beltrami _ (Qpoly_hom m hm)).1⟩

/-- Nodal set of `p` on `ℂ²`: the single Hopf fibre `z₁ = 0` (with multiplicity `m`). -/
theorem pz_eq_zero_iff (m : ℕ) (hm : 1 ≤ m) (z : ℂ × ℂ) : pz m z = 0 ↔ z.1 = 0 := by
  simp [pz, pow_eq_zero_iff (show m ≠ 0 by omega)]

/-- Nodal set of `q` on `ℂ²`: the two Hopf fibres `z₁ = 0` and `z₂ = 0` (`m ≥ 2`). -/
theorem qz_eq_zero_iff (m : ℕ) (hm : 2 ≤ m) (z : ℂ × ℂ) : qz m z = 0 ↔ z.1 = 0 ∨ z.2 = 0 := by
  have hs : (Real.sqrt m : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero']; exact_mod_cast (show 0 < m by omega)
  simp [qz, hs, pow_eq_zero_iff (show m - 1 ≠ 0 by omega)]

/-- **Non-equivalence of the root divisors.**  There is no linear substitution
`(z₁,z₂) ↦ (a z₁ + b z₂, c z₁ + d z₂)` (in particular no `U(2)` isometry, no `GL(2,ℂ)`/Möbius
transformation of `CP¹`) and no constant `λ` with `q = λ · p ∘ A`.  (`p ∘ A = (a z₁ + b z₂)^m`
always has a single root of multiplicity `m`; `q` has roots of multiplicities `(m−1, 1)`.) -/
theorem divisors_not_equivalent (m : ℕ) (hm : 2 ≤ m) :
    ¬ ∃ a b c d l : ℂ, ∀ z₁ z₂ : ℂ, qz m (z₁, z₂) = l * pz m (a * z₁ + b * z₂, c * z₁ + d * z₂) := by
  rintro ⟨a, b, c, d, l, h⟩
  have hs : (Real.sqrt m : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero']; exact_mod_cast (show 0 < m by omega)
  have hm0 : m ≠ 0 := by omega
  have h01 := h 0 1
  have h10 := h 1 0
  have h11 := h 1 1
  simp only [qz, pz, zero_pow (show m - 1 ≠ 0 by omega), mul_zero, mul_one, zero_add,
    add_zero, one_pow, mul_one] at h01 h10 h11
  rcases eq_or_ne l 0 with hl | hl
  · rw [hl, zero_mul] at h11; exact hs h11
  · have ha : a = 0 := pow_eq_zero_iff hm0 |>.mp ((mul_eq_zero.mp h10.symm).resolve_left hl)
    have hb : b = 0 := pow_eq_zero_iff hm0 |>.mp ((mul_eq_zero.mp h01.symm).resolve_left hl)
    rw [ha, hb, add_zero, zero_pow hm0, mul_zero] at h11
    exact hs h11

/-- **FBS3R-W091#2 (Prop. 14.3, no-go).**  For every `m ≥ 2`, `p = z₁^m` and
`q = √m z₁^{m−1} z₂`:
1. have the same integrated intensity `∫_{S³}|p|² = ∫_{S³}|q|² = 2π²/(m+1)` on the unit round `S³`
   (Hopf-coordinate volume integral, Eq. (107));
2. give fields `pX`, `qX` in the same signed curl shell (eigenvalue `m+2`);
3. hence every time trace that depends only on the shell index and the integrated intensity
   (normalised energy, helicity, viscosity-only histories of the single-shell construction)
   coincides for `p` and `q`;
4. but their nodal configurations differ (`q` vanishes at `(1,0) ∈ S³`, `p` does not; one Hopf
   fibre versus two) and their root divisors are not equivalent under any linear substitution. -/
theorem no_go_topology (m : ℕ) (hm : 2 ≤ m) :
    S3int (fun z => Complex.normSq (pz m z)) = 2 * π ^ 2 / (m + 1) ∧
    S3int (fun z => Complex.normSq (qz m z)) = 2 * π ^ 2 / (m + 1) ∧
    (APEX.Archive.W087.curlFrame (APEX.Archive.W087.lift (Ppoly m) • APEX.Archive.W087.Xplus) =
        ((m : ℂ) + 2) • (APEX.Archive.W087.lift (Ppoly m) • APEX.Archive.W087.Xplus) ∧
      APEX.Archive.W087.curlFrame (APEX.Archive.W087.lift (Qpoly m) • APEX.Archive.W087.Xplus) =
        ((m : ℂ) + 2) • (APEX.Archive.W087.lift (Qpoly m) • APEX.Archive.W087.Xplus)) ∧
    (∀ {α : Type} (F : ℕ → ℝ → α),
      F m (S3int (fun z => Complex.normSq (pz m z))) = F m (S3int (fun z => Complex.normSq (qz m z)))) ∧
    (pz m (1, 0) ≠ 0 ∧ qz m (1, 0) = 0) ∧
    ¬ ∃ a b c d l : ℂ, ∀ z₁ z₂ : ℂ, qz m (z₁, z₂) = l * pz m (a * z₁ + b * z₂, c * z₁ + d * z₂) := by
  have h1 := intensity_p m
  have h2 := intensity_q m (by omega)
  refine ⟨h1, h2, same_shell m (by omega), fun F => by rw [h1, h2], ⟨?_, ?_⟩,
    divisors_not_equivalent m hm⟩
  · rw [Ne, pz_eq_zero_iff m (by omega)]; simp
  · rw [qz_eq_zero_iff m hm]; simp

end APEX.Archive.W091

