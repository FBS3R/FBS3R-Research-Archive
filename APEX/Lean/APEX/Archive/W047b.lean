import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# FBS3R-W047#3 — exact closure (*Computable Multibranch Transfer Kernels …*)

Audit claim `FBS3R-W047#3`: «При d ≥ 3 единой скалярной видимости нет.» (Prop. 12.)
`APEX.Archive.W047` covered `d = 3`; here every `d ≥ 3`.

## Proved
* `no_scalar_visibility` / `no_scalar_visibility_ge3`: for every `d ≥ 3` there are Hermitian
  `d × d` kernels `K, K'` (all off-diagonal couplings `ηq`, the pair `0↔2` carrying phase
  `e^{∓iΦ}`) with equal diagonals and equal entrywise moduli that are **not** related by any
  diagonal-unitary gauge `K' = D K D*` (the cycle product `K₀₁K₁₂K₂₀ = (ηq)³e^{iΦ}` is a gauge
  invariant, `cycle_invariant`).
* `visibility_d2` (sharpness): for `d = 2`, diagonals and the pair modulus **do** determine a
  Hermitian kernel up to gauge, so `d ≥ 3` is the exact threshold.
-/

namespace APEX.Archive.W047b

open Complex Matrix

/-- `d = n + 3` branches: all off-diagonal couplings `η q`, except the `0 ↔ 2` pair carrying the
phase `e^{∓iΦ}`; diagonal `η`. For `n = 0` this is the paper's `K(Φ) = η Q(Φ)`. -/
noncomputable def Kd (n : ℕ) (η q Φ : ℝ) : Matrix (Fin (n + 3)) (Fin (n + 3)) ℂ := fun i j =>
  if i = j then (η : ℂ)
  else if i = 0 ∧ j = 2 then η * q * exp (-(Φ * I))
  else if i = 2 ∧ j = 0 then η * q * exp (Φ * I)
  else η * q

theorem cycle_invariant {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) (a b c : Fin d) (u : Fin d → ℂ)
    (hu : ∀ i, ‖u i‖ = 1) (h : ∀ i j, B i j = u i * A i j * star (u j)) :
    B a b * B b c * B c a = A a b * A b c * A c a := by
  have e : ∀ i, star (u i) * u i = 1 := by
    intro i
    have := Complex.mul_conj' (u i)
    rw [hu i] at this
    simpa [mul_comm] using this
  rw [h a b, h b c, h c a]
  calc u a * A a b * star (u b) * (u b * A b c * star (u c)) * (u c * A c a * star (u a))
      = (A a b * A b c * A c a) * ((star (u b) * u b) * (star (u c) * u c) * (star (u a) * u a)) := by
        ring
    _ = A a b * A b c * A c a := by rw [e, e, e]; ring

theorem h01 (n : ℕ) : (0 : Fin (n + 3)) ≠ 1 := by simp
theorem h12 (n : ℕ) : (1 : Fin (n + 3)) ≠ 2 := by
  rw [ne_eq, Fin.ext_iff]; simp; rw [Nat.mod_eq_of_lt (by omega)]; omega
theorem h02 (n : ℕ) : (0 : Fin (n + 3)) ≠ 2 := by
  rw [ne_eq, Fin.ext_iff]; simp; rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem Kd_cycle (n : ℕ) (η q Φ : ℝ) :
    Kd n η q Φ 0 1 * Kd n η q Φ 1 2 * Kd n η q Φ 2 0 = (η * q) ^ 3 * exp (Φ * I) := by
  have a := h01 n; have b := h12 n; have c := h02 n
  simp [Kd, a, b, c, a.symm, c.symm]; ring

theorem Kd_hermitian (n : ℕ) (η q Φ : ℝ) : (Kd n η q Φ).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Kd]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ite_false]
    by_cases h1 : j = 0 ∧ i = 2
    · obtain ⟨rfl, rfl⟩ := h1
      simp [h02 n, (h02 n).symm, ← Complex.exp_conj, Complex.conj_ofReal]
    · by_cases h2 : j = 2 ∧ i = 0
      · obtain ⟨rfl, rfl⟩ := h2
        simp [h02 n, (h02 n).symm, ← Complex.exp_conj, Complex.conj_ofReal]
      · have h1' : ¬ (i = 2 ∧ j = 0) := fun h => h1 ⟨h.2, h.1⟩
        have h2' : ¬ (i = 0 ∧ j = 2) := fun h => h2 ⟨h.2, h.1⟩
        simp [h1, h2, h1', h2']

theorem norm_exp_neg (Φ : ℝ) : ‖exp (-(Φ * I))‖ = 1 := by
  rw [show -(↑Φ * I) = ((-Φ : ℝ) : ℂ) * I by push_cast; ring]; exact norm_exp_ofReal_mul_I _

theorem Kd_norm (n : ℕ) (η q Φ Φ' : ℝ) (i j : Fin (n + 3)) :
    ‖Kd n η q Φ i j‖ = ‖Kd n η q Φ' i j‖ := by
  unfold Kd
  split_ifs <;> simp [norm_exp_neg, norm_exp_ofReal_mul_I]

theorem Kd_diag (n : ℕ) (η q Φ Φ' : ℝ) (i : Fin (n + 3)) : Kd n η q Φ i i = Kd n η q Φ' i i := by
  simp [Kd]

/-- **Prop. 12 of W047, every `d = n + 3 ≥ 3`.** For real `η, q ≠ 0` and `e^{iΦ} ≠ e^{iΦ'}`:
both kernels are Hermitian, have identical diagonals and identical entrywise moduli, but are not
related by any diagonal-unitary (branch) gauge. -/
theorem no_scalar_visibility (n : ℕ) (η q Φ Φ' : ℝ) (hη : η ≠ 0) (hq : q ≠ 0)
    (hΦ : exp (Φ * I) ≠ exp (Φ' * I)) :
    (Kd n η q Φ).IsHermitian ∧ (Kd n η q Φ').IsHermitian ∧
    (∀ i, Kd n η q Φ i i = Kd n η q Φ' i i) ∧
    (∀ i j, ‖Kd n η q Φ i j‖ = ‖Kd n η q Φ' i j‖) ∧
    ¬ ∃ u : Fin (n + 3) → ℂ, (∀ i, ‖u i‖ = 1) ∧
        ∀ i j, Kd n η q Φ' i j = u i * Kd n η q Φ i j * star (u j) := by
  refine ⟨Kd_hermitian _ _ _ _, Kd_hermitian _ _ _ _, Kd_diag n η q Φ Φ', Kd_norm n η q Φ Φ', ?_⟩
  rintro ⟨u, hu, h⟩
  have := cycle_invariant _ _ 0 1 2 u hu h
  rw [Kd_cycle, Kd_cycle] at this
  have hne : ((η : ℂ) * q) ^ 3 ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero (by exact_mod_cast hη) (by exact_mod_cast hq))
  exact hΦ (mul_left_cancel₀ hne this).symm

/-- **Exact claim `FBS3R-W047#3`**: for every `d ≥ 3` there are Hermitian `d × d` branch kernels
with the same diagonals and the same pair magnitudes that are not gauge equivalent. -/
theorem no_scalar_visibility_ge3 (d : ℕ) (hd : 3 ≤ d) :
    ∃ K K' : Matrix (Fin d) (Fin d) ℂ, K.IsHermitian ∧ K'.IsHermitian ∧
      (∀ i, K i i = K' i i) ∧ (∀ i j, ‖K i j‖ = ‖K' i j‖) ∧
      ¬ ∃ u : Fin d → ℂ, (∀ i, ‖u i‖ = 1) ∧ ∀ i j, K' i j = u i * K i j * star (u j) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 3 := ⟨d - 3, by omega⟩
  refine ⟨Kd n 1 1 0, Kd n 1 1 Real.pi, no_scalar_visibility n 1 1 0 Real.pi one_ne_zero one_ne_zero ?_⟩
  rw [Complex.exp_pi_mul_I]; simp; norm_num

/-- Sharpness: for `d ≤ 2` the diagonals and pair magnitudes **do** determine a Hermitian kernel
up to gauge (`d = 2` shown; `d ≤ 1` is trivial), so `d ≥ 3` is exactly the threshold. -/
theorem visibility_d2 (K K' : Matrix (Fin 2) (Fin 2) ℂ) (hK : K.IsHermitian) (hK' : K'.IsHermitian)
    (hdiag : ∀ i, K i i = K' i i) (hn : ‖K 0 1‖ = ‖K' 0 1‖) :
    ∃ u : Fin 2 → ℂ, (∀ i, ‖u i‖ = 1) ∧ ∀ i j, K' i j = u i * K i j * star (u j) := by
  have e10 : K 1 0 = star (K 0 1) := (hK.apply 1 0).symm
  have e10' : K' 1 0 = star (K' 0 1) := (hK'.apply 1 0).symm
  by_cases hz : K 0 1 = 0
  · have hz' : K' 0 1 = 0 := by rw [← norm_eq_zero, ← hn, hz, norm_zero]
    refine ⟨fun _ => 1, fun _ => by simp, fun i j => ?_⟩
    fin_cases i <;> fin_cases j <;> simp [hdiag, e10, e10', hz, hz']
  · set w := K' 0 1 / K 0 1
    have hw : ‖w‖ = 1 := by
      rw [norm_div, ← hn, div_self (by simpa using hz)]
    have hsw : star w * w = 1 := by
      have := Complex.mul_conj' w; rw [hw] at this; simpa [mul_comm] using this
    have hw1 : w * K 0 1 = K' 0 1 := by simp only [w]; field_simp
    refine ⟨![w, 1], fun i => by fin_cases i <;> simp [hw], fun i j => ?_⟩
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [← hdiag 0, mul_comm w, mul_assoc, mul_comm w, hsw, mul_one]
    · simp [hw1]
    · show K' 1 0 = ![w, 1] 1 * K 1 0 * star (![w, 1] 0)
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, one_mul]
      rw [e10, e10', ← hw1, star_mul', mul_comm]
    · simp [hdiag]

end APEX.Archive.W047b

