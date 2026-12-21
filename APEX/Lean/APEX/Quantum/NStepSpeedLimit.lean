import APEX.Quantum.CyclicSpeedLimit
import APEX.Quantum.SpeedLimit

/-!
# `N`-step quantum speed limit for arbitrary spectra (APEX-QI-9)

Claim.  If a pure state with energies `E_k ≥ 0` (weights `p_k`) passes through `N`
mutually orthogonal states at equal time steps `τ` (survival amplitudes vanish at
`τ, 2τ, …, (N-1)τ`), then

  `τ · ⟨E⟩ ≥ π ħ (N - 1) / N`,

and the constant is attained by the clock state (`cyclic_speed_limit_sharp`).
Margolus–Levitin (1998) prove this only for cyclic evolutions (commensurate spectrum);
`N = 2` is their single-step bound.

Proof structure.
1. `nstep_of_certificate` (APEX-QI-8): any trigonometric polynomial `f` of degree `< N`
   with `f(x) ≤ x` on `[0, ∞)` gives `τ⟨E⟩ ≥ f̂(0)`.
2. The certificate is **Vaaler's extremal minorant of the sawtooth** of degree `N - 1`
   (Vaaler, Bull. AMS 12 (1985) 183–216; see also Carneiro–Vaaler, arXiv:0809.4049,
   Thm 1 with `n = 0`): in the variable `x ∈ [0, 2π)`,

     `V_N(x) = π(N-1)/N + Σ_{j=1}^{N-1} ( -2π(N-j)/N² · cos jx - 2 J(j/N)/j · sin jx )`,
     `J(u) = π u (1-u) cot(πu) + u`,

   which satisfies `V_N(x) ≤ x` on `[0, 2π)` (one-sided error `π/N`).
3. `vaaler_extend`: periodicity extends `V_N ≤ x` from `[0, 2π)` to `[0, ∞)`.

Formal status.  Steps 1 and 3 and the final assembly are kernel-checked for every `N`.
Vaaler's inequality (step 2) enters as the explicit hypothesis `VaalerIneq N`; it is a
published theorem of harmonic analysis whose proof (Beurling's function, Poisson
summation) is not yet in Mathlib.  `vaaler_two` proves it for `N = 2`
(Margolus–Levitin); numerically `min (x - V_N x) ≥ -1e-15` on a 2·10⁶ grid for
`N ≤ 15` (`APEX/Audit/scripts/ml_nstep_certificates.py`).
-/

open Real Finset

namespace APEX.Quantum.NStepSpeedLimit

/-- Vaaler's weight `J(u) = π u (1-u) cot(πu) + u`. -/
noncomputable def J (u : ℝ) : ℝ := π * u * (1 - u) * (cos (π * u) / sin (π * u)) + u

/-- Cosine coefficients of the certificate. -/
noncomputable def a (N : ℕ) (j : ℕ) : ℝ := -(2 * π * ((N : ℝ) - j) / (N : ℝ) ^ 2)

/-- Sine coefficients of the certificate. -/
noncomputable def b (N : ℕ) (j : ℕ) : ℝ := -(2 * J ((j : ℝ) / N) / j)

/-- Vaaler's degree-`(N-1)` minorant of the sawtooth `x ↦ x` on `[0, 2π)`. -/
noncomputable def V (N : ℕ) (x : ℝ) : ℝ :=
  π * ((N : ℝ) - 1) / N + ∑ j ∈ Icc 1 (N - 1), (a N j * cos (j * x) + b N j * sin (j * x))

/-- Vaaler's one-sided inequality on one period (published theorem, used as input). -/
def VaalerIneq (N : ℕ) : Prop := ∀ x : ℝ, 0 ≤ x → x < 2 * π → V N x ≤ x

/-- `V_N` is `2π`-periodic. -/
theorem V_sub_period (N m : ℕ) (x : ℝ) : V N (x - m * (2 * π)) = V N x := by
  unfold V
  refine congrArg (fun t => π * ((N : ℝ) - 1) / N + t) (sum_congr rfl fun j _ => ?_)
  have h : (j : ℝ) * (x - m * (2 * π)) = j * x - ((j * m : ℕ) : ℝ) * (2 * π) := by
    push_cast; ring
  rw [h, cos_sub_nat_mul_two_pi, sin_sub_nat_mul_two_pi]

/-- Periodic extension: Vaaler's inequality on `[0, 2π)` gives `V_N(x) ≤ x` for all `x ≥ 0`. -/
theorem vaaler_extend {N : ℕ} (hV : VaalerIneq N) {x : ℝ} (hx : 0 ≤ x) : V N x ≤ x := by
  have h2π : 0 < 2 * π := by positivity
  set m := ⌊x / (2 * π)⌋₊
  have hm1 : (m : ℝ) ≤ x / (2 * π) := Nat.floor_le (div_nonneg hx h2π.le)
  have hm2 : x / (2 * π) < m + 1 := Nat.lt_floor_add_one _
  have e1 : (m : ℝ) * (2 * π) ≤ x := by rwa [le_div_iff₀ h2π] at hm1
  have e2 : x < (m + 1) * (2 * π) := by rwa [div_lt_iff₀ h2π] at hm2
  have hy := hV (x - m * (2 * π)) (by linarith) (by linarith)
  rw [V_sub_period] at hy
  have : 0 ≤ (m : ℝ) * (2 * π) := by positivity
  linarith

/-- **`N`-step speed limit, arbitrary spectrum** (conditional only on Vaaler's published
inequality): `N` equally spaced mutually orthogonal states force `τ⟨E⟩ ≥ π(N-1)/N`. -/
theorem nstep_speed_limit {ι : Type*} (s : Finset ι) {N : ℕ} (hV : VaalerIneq N)
    (p E : ι → ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (hp : ∀ k ∈ s, 0 ≤ p k) (hsum : ∑ k ∈ s, p k = 1) (hE : ∀ k ∈ s, 0 ≤ E k)
    (horth : ∀ j, 1 ≤ j → j < N →
      ∑ k ∈ s, (p k : ℂ) * Complex.exp (((-(j * (E k * τ)) : ℝ) : ℂ) * Complex.I) = 0) :
    π * ((N : ℝ) - 1) / N ≤ τ * ∑ k ∈ s, p k * E k :=
  APEX.Quantum.CyclicSpeedLimit.nstep_of_certificate s p E hτ hp hsum hE _ (a N) (b N)
    (fun _ hx => vaaler_extend hV hx) horth

/-- Vaaler's inequality for `N = 2` is the Margolus–Levitin inequality. -/
theorem vaaler_two : VaalerIneq 2 := by
  intro x hx _hx2
  have hJ : J ((1 : ℕ) / (2 : ℕ)) = 1 / 2 := by
    unfold J
    have : π * (((1 : ℕ) : ℝ) / ((2 : ℕ) : ℝ)) = π / 2 := by push_cast; ring
    rw [this, cos_pi_div_two]; push_cast; ring
  have hc := APEX.Quantum.SpeedLimit.ml_core hx
  have hpi := pi_pos
  simp only [V, a, b, show Icc 1 (2 - 1) = {1} from rfl, sum_singleton, hJ]
  push_cast
  have h3 := mul_le_mul_of_nonneg_left hc (by positivity : (0 : ℝ) ≤ π / 2)
  have h2 : π / 2 * (1 - 2 / π * (x + sin x)) = π / 2 - (x + sin x) := by field_simp
  rw [h2] at h3
  norm_num
  nlinarith

end APEX.Quantum.NStepSpeedLimit
