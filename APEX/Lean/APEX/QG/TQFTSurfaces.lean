import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Dimensions of 2+1D TQFT state spaces on closed surfaces of every genus (APEX-QG-2)

**Status: KNOWN_RESULT (Verlinde 1988; Moore–Seiberg), formalized here for two modular
categories.** In a 2+1-dimensional topological quantum field theory (the setting of 2+1 quantum
gravity with `Λ > 0` à la Witten, and of topological phases), the state space `V(Σ_g)` on a closed
orientable surface of genus `g` has a dimension fixed by the fusion rules alone: cut `Σ_g` along a
pants decomposition and count admissible labellings. Gluing `g − 1` handles onto a torus gives

  `dim V(Σ_g) = tr (Ω^(g−1))`,  `Ω = Σ_c N_c N_cᵀ`  (`g ≥ 1`),

and Verlinde's formula rewrites this as `Σ_a S_{0a}^{2−2g}`.

## What is proved (for all `g`, not just numerically)
**Ising** (`1, σ, ψ`):
* `ising_fusion`: `σσ = 1 + ψ`, `σψ = σ`, `ψψ = 1` (as matrix identities).
* `ising_Omega`: `Ω = !![3,0,1; 0,4,0; 1,0,3]`.
* `ising_dim`: `tr Ω^k = 2·4^k + 2^k`, i.e. `dim V(Σ_g) = 2^(g−1) (2^g + 1)`.
* `ising_S_sq`, `ising_verlinde_sigma`, `ising_verlinde_psi`: the modular `S`-matrix satisfies
  `S² = 1` and diagonalises the fusion matrices with eigenvalues `S_{ba}/S_{0a}` (Verlinde formula).
* `ising_dim_verlinde`: `tr Ω^k = Σ_a (1/S_{0a})^(2k)`.

**Fibonacci** (`1, τ`, `ττ = 1 + τ`):
* `fib_Omega`: `Ω = !![2,1; 1,3]`; `fib_dim`: `tr Ω^k = λ₊^k + λ₋^k`, `λ± = (5 ± √5)/2`;
* `fib_dim_rec`: integer recursion `d_{k+2} = 5 d_{k+1} − 5 d_k` (`2, 5, 15, 50, 175, …`);
* `fib_quantum_dims`: `λ₊ = 1/S₀₀² = D²` and `λ₋ = 1/S₀τ² = D²/φ²` (Verlinde form).

**Not proved here (literature):** the TQFT axioms themselves, the Reshetikhin–Turaev / Turaev–Viro
constructions, `TV(Σ_g × S¹) = dim V_{Z(C)}(Σ_g) = (dim V_C(Σ_g))²`. Nothing here is a statement
about the physical topology of spacetime or a theory of 3+1D quantum gravity.
-/

namespace APEX.QG.TQFTSurfaces

open Matrix

/-! ## Ising -/

/-- Fusion matrix of `σ`: `(Nσ)_{bc} = N_{σ b}^c`, labels `0 = 1, 1 = σ, 2 = ψ`. -/
def Nσ : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, 0; 1, 0, 1; 0, 1, 0]
/-- Fusion matrix of `ψ`. -/
def Nψ : Matrix (Fin 3) (Fin 3) ℤ := !![0, 0, 1; 0, 1, 0; 1, 0, 0]

theorem ising_fusion : Nσ * Nσ = 1 + Nψ ∧ Nσ * Nψ = Nσ ∧ Nψ * Nψ = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Nσ, Nψ, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]

/-- Handle operator `Ω = Σ_c N_c N_cᵀ`. -/
def ΩI : Matrix (Fin 3) (Fin 3) ℤ := 1 + Nσ * Nσᵀ + Nψ * Nψᵀ

theorem Nσ_symm : Nσᵀ = Nσ := by ext i j; fin_cases i <;> fin_cases j <;> rfl
theorem Nψ_symm : Nψᵀ = Nψ := by ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem ising_Omega : ΩI = !![3, 0, 1; 0, 4, 0; 1, 0, 3] := by
  rw [ΩI, Nσ_symm, Nψ_symm, ising_fusion.1, ising_fusion.2.2]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Nψ, Matrix.one_apply] <;> norm_num

theorem ising_Omega_pow (k : ℕ) :
    (2 : ℤ) • ΩI ^ k = !![4 ^ k + 2 ^ k, 0, 4 ^ k - 2 ^ k; 0, 2 * 4 ^ k, 0;
      4 ^ k - 2 ^ k, 0, 4 ^ k + 2 ^ k] := by
  induction k with
  | zero =>
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply] <;> norm_num
  | succ k ih =>
    rw [pow_succ, ← smul_mul_assoc, ih, ising_Omega]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, pow_succ] <;> ring

/-- `dim V(Σ_{k+1}) = tr Ω^k = 2·4^k + 2^k`. -/
theorem ising_dim (k : ℕ) : (ΩI ^ k).trace = 2 * 4 ^ k + 2 ^ k := by
  have h := congrArg Matrix.trace (ising_Omega_pow k)
  rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_fin_three] at h
  simp at h
  rw [Matrix.trace_fin_three]
  linarith

/-- Genus form: `dim V(Σ_g) = 2^(g−1) (2^g + 1)` for `g ≥ 1`. -/
theorem ising_dim_genus (g : ℕ) (hg : 1 ≤ g) :
    (ΩI ^ (g - 1)).trace = 2 ^ (g - 1) * (2 ^ g + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
  rw [ising_dim]; simp only [Nat.add_sub_cancel]
  rw [show (4 : ℤ) ^ k = 2 ^ k * 2 ^ k by rw [← mul_pow]; norm_num]
  ring

/-- Ising modular `S`-matrix. -/
noncomputable def SI : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 / 2, √2 / 2, 1 / 2; √2 / 2, 0, -√2 / 2; 1 / 2, -√2 / 2, 1 / 2]

private theorem s2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)

theorem ising_S_sq : SI * SI = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [SI, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;>
    nlinarith [s2]

/-- Verlinde formula for `σ`: `Nσ = S · diag(S_{σa}/S_{0a}) · S`. -/
theorem ising_verlinde_sigma :
    (Nσ.map (Int.cast : ℤ → ℝ)) = SI * !![√2, 0, 0; 0, 0, 0; 0, 0, -√2] * SI := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Nσ, SI, Matrix.mul_apply, Fin.sum_univ_three] <;>
    nlinarith [s2]

theorem ising_verlinde_psi :
    (Nψ.map (Int.cast : ℤ → ℝ)) = SI * !![1, 0, 0; 0, -1, 0; 0, 0, 1] * SI := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Nψ, SI, Matrix.mul_apply, Fin.sum_univ_three] <;>
    nlinarith [s2]

/-- Verlinde dimension formula: `Σ_a (1/S_{0a})^(2k) = tr Ω^k`. -/
theorem ising_dim_verlinde (k : ℕ) :
    ∑ a : Fin 3, (1 / SI 0 a) ^ (2 * k) = ((ΩI ^ k).trace : ℝ) := by
  rw [ising_dim]
  simp only [Fin.sum_univ_three, SI]
  simp
  rw [pow_mul, pow_mul, Real.sq_sqrt (by norm_num)]; norm_num; ring

/-! ## Fibonacci -/

/-- Fusion matrix of `τ` (labels `0 = 1, 1 = τ`). -/
def Nτ : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 1]

theorem fib_fusion : Nτ * Nτ = 1 + Nτ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Nτ, Matrix.mul_apply, Matrix.one_apply]

def ΩF : Matrix (Fin 2) (Fin 2) ℤ := 1 + Nτ * Nτᵀ

theorem Nτ_symm : Nτᵀ = Nτ := by ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem fib_Omega : ΩF = !![2, 1; 1, 3] := by
  rw [ΩF, Nτ_symm, fib_fusion]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Nτ, Matrix.one_apply] <;> norm_num

theorem fib_Omega_sq :
    ΩF * ΩF = (5 : ℤ) • ΩF - (5 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  rw [fib_Omega]; ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Fin.sum_univ_two] <;> simp

/-- `dim V(Σ_{k+1}) = tr Ω^k`. -/
def fibDim (k : ℕ) : ℤ := (ΩF ^ k).trace

theorem fib_dim_rec (k : ℕ) : fibDim (k + 2) = 5 * fibDim (k + 1) - 5 * fibDim k := by
  unfold fibDim
  rw [pow_add, pow_two, ← mul_assoc, show ΩF ^ k * ΩF * ΩF = ΩF ^ k * (ΩF * ΩF) by
    rw [mul_assoc], fib_Omega_sq, mul_sub, mul_smul_comm, mul_smul_comm, mul_one, pow_succ,
    Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul]
  simp [smul_eq_mul]

theorem fib_dim_values : fibDim 0 = 2 ∧ fibDim 1 = 5 ∧ fibDim 2 = 15 ∧ fibDim 3 = 50 ∧
    fibDim 4 = 175 := by
  have h0 : fibDim 0 = 2 := by simp [fibDim]
  have h1 : fibDim 1 = 5 := by
    simp [fibDim, fib_Omega, Matrix.trace_fin_two]
  have h2 : fibDim 2 = 15 := by rw [fib_dim_rec, h1, h0]; norm_num
  have h3 : fibDim 3 = 50 := by rw [fib_dim_rec, h2, h1]; norm_num
  have h4 : fibDim 4 = 175 := by rw [fib_dim_rec, h3, h2]; norm_num
  exact ⟨h0, h1, h2, h3, h4⟩

noncomputable def lp : ℝ := (5 + √5) / 2
noncomputable def lm : ℝ := (5 - √5) / 2

private theorem s5 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)

theorem fib_dim (k : ℕ) : (fibDim k : ℝ) = lp ^ k + lm ^ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => simp [fibDim]; norm_num
    | 1, _ =>
      simp [fibDim, fib_Omega, Matrix.trace_fin_two, lp, lm]; ring
    | k + 2, ih =>
      rw [fib_dim_rec]; push_cast
      rw [ih (k + 1) (by omega), ih k (by omega)]
      have hp : lp ^ 2 = 5 * lp - 5 := by unfold lp; nlinarith [s5]
      have hm : lm ^ 2 = 5 * lm - 5 := by unfold lm; nlinarith [s5]
      linear_combination (-lp ^ k) * hp + (-lm ^ k) * hm

/-- Verlinde form for Fibonacci: with `φ = (1+√5)/2` and total quantum dimension `D² = 1 + φ²`,
`S₀₀ = 1/D`, `S₀τ = φ/D`, one has `1/S₀₀² = D² = λ₊` and `1/S₀τ² = D²/φ² = λ₋`, hence
`dim V(Σ_{k+1}) = Σ_a S_{0a}^{−2k}`. -/
theorem fib_quantum_dims :
    (1 + ((1 + √5) / 2) ^ 2) = lp ∧ (1 + ((1 + √5) / 2) ^ 2) / ((1 + √5) / 2) ^ 2 = lm := by
  have hφ : (0 : ℝ) < (1 + √5) / 2 := by positivity
  refine ⟨by unfold lp; nlinarith [s5], ?_⟩
  rw [div_eq_iff (by positivity)]
  unfold lm; nlinarith [s5]

end APEX.QG.TQFTSurfaces
