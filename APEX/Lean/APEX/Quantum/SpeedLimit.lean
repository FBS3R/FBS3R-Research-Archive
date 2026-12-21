import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Quantum speed limits: Margolus–Levitin and a Mandelstam–Tamm-type bound

Physical background (APEX-QI-6).  A pure state `ψ = Σ_k c_k |E_k⟩` of a system with
Hamiltonian `H ≥ 0` evolves as `ψ(t) = Σ_k c_k e^{-i E_k t/ħ} |E_k⟩`; its survival
amplitude is `⟨ψ|ψ(t)⟩ = Σ_k p_k e^{-i E_k t/ħ}` with `p_k = |c_k|²`.  The state becomes
orthogonal to itself at time `t` iff this sum vanishes.  We work in units `ħ = 1` and
with an arbitrary finite spectral decomposition, so every statement below is about
the numbers `p_k ≥ 0`, `Σ p_k = 1`, `E_k`.

Main results (all standard-axiom, no `sorry`):

* `ml_core` — the trigonometric inequality `cos x ≥ 1 - (2/π)(x + sin x)` for `x ≥ 0`.
* `margolus_levitin` — if `E_k ≥ 0` and the survival amplitude vanishes at `t ≥ 0`,
  then `t · ⟨E⟩ ≥ π/2` (Margolus–Levitin 1998, units `ħ = 1`).
* `margolus_levitin_sharp` — the bound is attained by the two-level state
  `(|0⟩ + |E⟩)/√2` at `t = π/E`.
* `orthogonal_steps_le` — computronium form: `N` successive orthogonal states in total
  time `T` force `N · (π/2) ≤ T · ⟨E⟩`, i.e. at most `2⟨E⟩T/π` orthogonal
  operations (Lloyd's "ultimate laptop" count), for any `N`.
* `mandelstam_tamm_weak` — for any real spectrum, orthogonality at time `t` forces
  `t² · Var(E) ≥ 2` (a Mandelstam–Tamm-type bound with constant `√2` in place of the
  sharp `π/2`).

These are known theorems of physics; what is new here is only the machine-checked
form.  The physical identification `p_k = |⟨E_k|ψ⟩|²` is the spectral theorem and is
taken as the modelling input.
-/

open Real

namespace APEX.Quantum.SpeedLimit

/-- `cos x ≥ 1 - (2/π)(x + sin x)` for all `x ≥ 0` (the Margolus–Levitin inequality). -/
theorem ml_core {x : ℝ} (hx : 0 ≤ x) : 1 - 2 / π * (x + sin x) ≤ cos x := by
  have hpi := pi_pos
  rcases le_or_gt x (π / 2) with h1 | h1
  · -- `cos x = sin (π/2 - x) ≥ (2/π)(π/2 - x)` and `sin x ≥ 0`
    have hs : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx (by linarith)
    have h := mul_le_sin (x := π / 2 - x) (by linarith) (by linarith)
    rw [sin_pi_div_two_sub] at h
    have : 2 / π * (π / 2 - x) = 1 - 2 / π * x := by field_simp
    nlinarith [div_pos two_pos hpi]
  rcases le_or_gt x π with h2 | h2
  · -- `y = π - x ∈ [0, π/2)`: need `y - sin y ≤ (π/2)(1 - cos y)`
    set y := π - x with hy
    have hy0 : 0 ≤ y := by linarith
    have hy1 : y < π / 2 := by linarith
    have hxy : x = π - y := by linarith
    rw [hxy, cos_pi_sub, sin_pi_sub]
    have hc : 0 < cos y := cos_pos_of_mem_Ioo ⟨by linarith, hy1⟩
    have ht := le_tan hy0 hy1
    rw [tan_eq_sin_div_cos, le_div_iff₀ hc] at ht
    have hc1 : cos y ≤ 1 := cos_le_one y
    -- `y - sin y ≤ y (1 - cos y) ≤ (π/2)(1 - cos y)`
    have key : y - sin y ≤ π / 2 * (1 - cos y) := by nlinarith
    have : 2 / π * (π - y + sin y) = 2 - 2 / π * (y - sin y) := by field_simp; ring
    rw [this]
    have h3 : 2 / π * (y - sin y) ≤ 1 - cos y := by
      calc 2 / π * (y - sin y) ≤ 2 / π * (π / 2 * (1 - cos y)) :=
            mul_le_mul_of_nonneg_left key (by positivity)
        _ = 1 - cos y := by field_simp
    linarith
  · -- `x ≥ π`: `x + sin x ≥ π`, so the left side is `≤ -1`
    have h := sin_le (x := x - π) (by linarith)
    rw [sin_sub_pi] at h
    have : π ≤ x + sin x := by linarith
    have h4 : 2 ≤ 2 / π * (x + sin x) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hpi]; linarith
    linarith [neg_one_le_cos x]

variable {ι : Type*} (s : Finset ι)

/-- Real form of Margolus–Levitin: if `Σ p_k cos(E_k t) = 0` and `Σ p_k sin(E_k t) = 0`
with `p ≥ 0`, `Σ p = 1`, `E ≥ 0`, `t ≥ 0`, then `t Σ p_k E_k ≥ π/2`. -/
theorem margolus_levitin_real (p E : ι → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hp : ∀ k ∈ s, 0 ≤ p k) (hsum : ∑ k ∈ s, p k = 1) (hE : ∀ k ∈ s, 0 ≤ E k)
    (hre : ∑ k ∈ s, p k * cos (E k * t) = 0) (him : ∑ k ∈ s, p k * sin (E k * t) = 0) :
    π / 2 ≤ t * ∑ k ∈ s, p k * E k := by
  have hpi := pi_pos
  have hle : ∑ k ∈ s, p k * (1 - 2 / π * (E k * t + sin (E k * t))) ≤
      ∑ k ∈ s, p k * cos (E k * t) :=
    Finset.sum_le_sum fun k hk =>
      mul_le_mul_of_nonneg_left (ml_core (mul_nonneg (hE k hk) ht)) (hp k hk)
  have hexp : ∑ k ∈ s, p k * (1 - 2 / π * (E k * t + sin (E k * t))) =
      ∑ k ∈ s, p k - 2 / π * (t * ∑ k ∈ s, p k * E k) -
        2 / π * ∑ k ∈ s, p k * sin (E k * t) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hexp, hsum, him, hre] at hle
  have : 2 / π * (t * ∑ k ∈ s, p k * E k) ≥ 1 := by linarith
  have h2 : 2 / π * (t * ∑ k ∈ s, p k * E k) * (π / 2) = t * ∑ k ∈ s, p k * E k := by
    field_simp
  nlinarith

/-- **Margolus–Levitin.** If the survival amplitude `Σ p_k e^{-i E_k t}` vanishes at
`t ≥ 0`, with `p` a probability vector and `E ≥ 0`, then `t ⟨E⟩ ≥ π/2` (`ħ = 1`). -/
theorem margolus_levitin (p E : ι → ℝ) {t : ℝ} (ht : 0 ≤ t)
    (hp : ∀ k ∈ s, 0 ≤ p k) (hsum : ∑ k ∈ s, p k = 1) (hE : ∀ k ∈ s, 0 ≤ E k)
    (horth : ∑ k ∈ s, (p k : ℂ) * Complex.exp (↑(-(E k * t)) * Complex.I) = 0) :
    π / 2 ≤ t * ∑ k ∈ s, p k * E k := by
  have hre := congrArg Complex.re horth
  have him := congrArg Complex.im horth
  simp only [Complex.re_sum, Complex.im_sum, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, cos_neg, sin_neg,
    Complex.zero_re, Complex.zero_im, mul_neg, Finset.sum_neg_distrib, neg_eq_zero] at hre him
  exact margolus_levitin_real s p E ht hp hsum hE hre him

/-- The Margolus–Levitin bound is sharp: the two-level state `(|0⟩ + |E⟩)/√2`
(`p = (1/2, 1/2)`, energies `0, E`) is orthogonal to itself at `t = π/E`, where
`t ⟨E⟩ = π/2` exactly. -/
theorem margolus_levitin_sharp {E : ℝ} (hE : 0 < E) :
    let p : Fin 2 → ℝ := fun _ => 1 / 2
    let En : Fin 2 → ℝ := ![0, E]
    (∑ k, (p k : ℂ) * Complex.exp (↑(-(En k * (π / E))) * Complex.I) = 0) ∧
      (π / E) * ∑ k, p k * En k = π / 2 := by
  intro p En
  have hE' : E ≠ 0 := hE.ne'
  constructor
  · simp only [Fin.sum_univ_two, p, En, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, neg_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one]
    have : E * (π / E) = π := by field_simp
    rw [this, Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
    push_cast; ring
  · simp only [Fin.sum_univ_two, p, En, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp; ring

/-- **Computronium count.** A system with mean energy `Ē ≥ 0` (conserved) that passes
through `N` states, each orthogonal to the previous one, with gaps `τ_1, …, τ_N`
(each gap satisfying Margolus–Levitin, `τ_i Ē ≥ π/2`) needs total time
`T = Σ τ_i` with `N · π/2 ≤ T · Ē`: at most `2 Ē T / π` orthogonal operations
(Margolus–Levitin; Lloyd 2000). -/
theorem orthogonal_steps_le {N : ℕ} (τ : Fin N → ℝ) {Ebar : ℝ}
    (hML : ∀ i, π / 2 ≤ τ i * Ebar) :
    N * (π / 2) ≤ (∑ i, τ i) * Ebar := by
  rw [Finset.sum_mul]
  calc (N : ℝ) * (π / 2) = ∑ _i : Fin N, π / 2 := by simp
    _ ≤ ∑ i, τ i * Ebar := Finset.sum_le_sum fun i _ => hML i

/-- **Mandelstam–Tamm type bound** (constant `√2`). For any real spectrum, if the
survival amplitude vanishes at time `t`, then `t² Var(E) ≥ 2`, where
`Var(E) = Σ p_k (E_k - ⟨E⟩)²`. -/
theorem mandelstam_tamm_weak (p E : ι → ℝ) {t : ℝ}
    (hp : ∀ k ∈ s, 0 ≤ p k) (hsum : ∑ k ∈ s, p k = 1)
    (horth : ∑ k ∈ s, (p k : ℂ) * Complex.exp (↑(-(E k * t)) * Complex.I) = 0) :
    2 ≤ t ^ 2 * ∑ k ∈ s, p k * (E k - ∑ j ∈ s, p j * E j) ^ 2 := by
  set Eb := ∑ j ∈ s, p j * E j
  -- multiply the amplitude by the phase `e^{i Ē t}`: the shifted amplitude vanishes too
  have hshift : ∑ k ∈ s, (p k : ℂ) * Complex.exp (↑(-((E k - Eb) * t)) * Complex.I) = 0 := by
    have : ∑ k ∈ s, (p k : ℂ) * Complex.exp (↑(-((E k - Eb) * t)) * Complex.I) =
        Complex.exp (↑(Eb * t) * Complex.I) *
          ∑ k ∈ s, (p k : ℂ) * Complex.exp (↑(-(E k * t)) * Complex.I) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      push_cast; ring
    rw [this, horth, mul_zero]
  have hre := congrArg Complex.re hshift
  simp only [Complex.re_sum, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, cos_neg,
    Complex.zero_re] at hre
  have hle : ∑ k ∈ s, p k * (1 - ((E k - Eb) * t) ^ 2 / 2) ≤
      ∑ k ∈ s, p k * cos ((E k - Eb) * t) :=
    Finset.sum_le_sum fun k hk =>
      mul_le_mul_of_nonneg_left one_sub_sq_div_two_le_cos (hp k hk)
  have hexp : ∑ k ∈ s, p k * (1 - ((E k - Eb) * t) ^ 2 / 2) =
      ∑ k ∈ s, p k - (1 / 2) * (t ^ 2 * ∑ k ∈ s, p k * (E k - Eb) ^ 2) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hexp, hsum, hre] at hle
  linarith

end APEX.Quantum.SpeedLimit
