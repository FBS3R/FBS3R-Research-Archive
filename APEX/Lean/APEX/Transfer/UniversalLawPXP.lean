import APEX.PXP.Explicit
import APEX.Archive.W097
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecificLimits.Fibonacci
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-!
# PXP: exact closed forms of the moments and exact cumulant slopes

`M k n = Tr Aₙ^k` for the open PXP chain (Fibonacci cube), `dimR n = |𝒞ₙ| = F_{n+2}`
(`APEX.Archive.W097.card_Cfg`), `mom k n = M k n / dimR n` (moments of the spectral measure).

**Exact closed forms** (all `n`, from the proven generating functions
`second_moment_gf` (new), `APEX.PXP.fourth_moment_gf`, `APEX.PXP.sixth_moment_gf` and
cancellation of `(1 - z - z²)^e` in `ℤ⟦z⟧`):
* `M2_closed` : `5 Tr Aₙ² = (4n+4) F_n + 2n F_{n+1}`,
* `M4_closed` : `25 Tr Aₙ⁴ = (60n²+36n−24) F_n − 22n F_{n+1}`,
* `M6_closed` : `5 Tr Aₙ⁶ = (72n³−132n²+16n+40) F_n + (−24n³+48n²−10n) F_{n+1}`.

**Exact cumulant asymptotics.** With `κ₂ = m₂`, `κ₄ = m₄ − 3m₂²`, `κ₆ = m₆ − 15m₄m₂ + 30m₂³`
(the cumulants, odd moments being zero for PXP):
* `kappa2_exact/4/6` : `κ_j(n) − (a_j n + b_j) = ψⁿ · E_j(φ, F_n, ψⁿ, n) / dim_n^{j/2}` exactly, with
  explicit polynomials `E_j`;
* `kappa2_asymp/4/6` : `κ_j(n) − (a_j n + b_j) → 0`;  `kappa2_slope/4/6` : `κ_j(n+1) − κ_j(n) → a_j`,
where
`a₂ = 1 − 1/√5 = (5−√5)/5`,  `b₂ = (6−2√5)/5`,
`a₄ = (67√5 − 175)/25`,     `b₄ = (84√5 − 204)/25`,
`a₆ = (6025 − 2609√5)/25`,  `b₆ = (4764 − 2068√5)/25`.
The polynomial identities `key2/4/6` are checked by `linear_combination` from `φ² = φ + 1`.
-/

namespace APEX.Transfer.UniversalLaw

open PowerSeries APEX.PXP

/-! ### Exact Fibonacci closed forms of the PXP moments -/

/-- `F_{m+j} = F_{j-1} F_m + F_j F_{m+1}` for small `j`. -/
lemma fib2 (m : ℕ) : (Nat.fib (m + 2) : ℤ) = 1 * Nat.fib m + 1 * Nat.fib (m + 1) := by
  have h := Nat.fib_add m 1
  rw [show m + 1 + 1 = m + 2 from rfl, show Nat.fib 1 = 1 by decide,
    show Nat.fib (1 + 1) = 1 by decide] at h
  rw [h]; push_cast; ring

lemma fib3 (m : ℕ) : (Nat.fib (m + 3) : ℤ) = 1 * Nat.fib m + 2 * Nat.fib (m + 1) := by
  have h := Nat.fib_add m 2
  rw [show m + 2 + 1 = m + 3 from rfl, show Nat.fib 2 = 1 by decide,
    show Nat.fib (2 + 1) = 2 by decide] at h
  rw [h]; push_cast; ring

lemma fib4 (m : ℕ) : (Nat.fib (m + 4) : ℤ) = 2 * Nat.fib m + 3 * Nat.fib (m + 1) := by
  have h := Nat.fib_add m 3
  rw [show m + 3 + 1 = m + 4 from rfl, show Nat.fib 3 = 2 by decide,
    show Nat.fib (3 + 1) = 3 by decide] at h
  rw [h]; push_cast; ring

lemma fib5 (m : ℕ) : (Nat.fib (m + 5) : ℤ) = 3 * Nat.fib m + 5 * Nat.fib (m + 1) := by
  have h := Nat.fib_add m 4
  rw [show m + 4 + 1 = m + 5 from rfl, show Nat.fib 4 = 3 by decide,
    show Nat.fib (4 + 1) = 5 by decide] at h
  rw [h]; push_cast; ring

lemma fib6 (m : ℕ) : (Nat.fib (m + 6) : ℤ) = 5 * Nat.fib m + 8 * Nat.fib (m + 1) := by
  have h := Nat.fib_add m 5
  rw [show m + 5 + 1 = m + 6 from rfl, show Nat.fib 5 = 5 by decide,
    show Nat.fib (5 + 1) = 8 by decide] at h
  rw [h]; push_cast; ring

lemma fib7 (m : ℕ) : (Nat.fib (m + 7) : ℤ) = 8 * Nat.fib m + 13 * Nat.fib (m + 1) := by
  have h := Nat.fib_add m 6
  rw [show m + 6 + 1 = m + 7 from rfl, show Nat.fib 6 = 8 by decide,
    show Nat.fib (6 + 1) = 13 by decide] at h
  rw [h]; push_cast; ring

lemma fib8 (m : ℕ) : (Nat.fib (m + 8) : ℤ) = 13 * Nat.fib m + 21 * Nat.fib (m + 1) := by
  have h := Nat.fib_add m 7
  rw [show m + 7 + 1 = m + 8 from rfl, show Nat.fib 7 = 13 by decide,
    show Nat.fib (7 + 1) = 21 by decide] at h
  rw [h]; push_cast; ring

lemma fib9 (m : ℕ) : (Nat.fib (m + 9) : ℤ) = 21 * Nat.fib m + 34 * Nat.fib (m + 1) := by
  have h := Nat.fib_add m 8
  rw [show m + 8 + 1 = m + 9 from rfl, show Nat.fib 8 = 21 by decide,
    show Nat.fib (8 + 1) = 34 by decide] at h
  rw [h]; push_cast; ring


lemma M2_vals : M 2 0 = 0 ∧ M 2 1 = 2 := by
  unfold M; exact ⟨by decide +kernel, by decide +kernel⟩

theorem second_moment_gf :
    PowerSeries.mk (fun n => M 2 n) * (1 - X - X ^ 2) ^ 2 =
      ((2 * Polynomial.X : Polynomial ℤ) : PowerSeries ℤ) := by
  have e := numerator_eq 1 le_rfl (2 * Polynomial.X)
  simp only [show 2 * 1 = 2 by rfl, show 1 + 1 = 2 by rfl] at e
  apply e
  · compute_degree!
  · intro n hn
    set S := PowerSeries.mk (fun n => M 2 n) with hS
    have hD : S * (1 - X - X ^ 2) ^ 2 =
        X ^ 0 * S - 2 * (X ^ 1 * S) - X ^ 2 * S + 2 * (X ^ 3 * S) + X ^ 4 * S := by ring
    obtain ⟨h0, h1⟩ := M2_vals
    rw [hD]
    simp only [map_sub, map_add, coeff_ofNat_mul, hS, coeff_X_pow_mul_mk]
    interval_cases n <;> simp [h0, h1, Polynomial.coeff_X, coeff_X_pow_mul_mk]

/-- Cancellation of a nonzero power of `1 - z - z²`. -/
lemma cancel_D {f g : ℕ → ℤ} (e : ℕ)
    (h : PowerSeries.mk f * (1 - X - X ^ 2) ^ e = PowerSeries.mk g * (1 - X - X ^ 2) ^ e) :
    f = g := by
  have hD : ((1 : PowerSeries ℤ) - X - X ^ 2) ^ e ≠ 0 := by
    refine pow_ne_zero _ (fun h0 => ?_)
    have := congrArg (PowerSeries.constantCoeff) h0
    simp at this
  have := mul_right_cancel₀ hD h
  funext n
  have := congrArg (coeff n) this
  simpa using this

def c2 (n : ℕ) : ℤ := (4 * n + 4) * Nat.fib n + 2 * n * Nat.fib (n + 1)
def c4 (n : ℕ) : ℤ := (60 * n ^ 2 + 36 * n - 24) * Nat.fib n - 22 * n * Nat.fib (n + 1)
def c6 (n : ℕ) : ℤ := (72 * n ^ 3 - 132 * n ^ 2 + 16 * n + 40) * Nat.fib n +
  (-24 * n ^ 3 + 48 * n ^ 2 - 10 * n) * Nat.fib (n + 1)

lemma mk_smul (c : ℤ) (f : ℕ → ℤ) :
    PowerSeries.mk (fun n => c * f n) = PowerSeries.C c * PowerSeries.mk f := by
  ext n; simp

theorem gf_c2 : PowerSeries.mk c2 * (1 - X - X ^ 2) ^ 2 =
    ((10 * Polynomial.X : Polynomial ℤ) : PowerSeries ℤ) := by
  ext n
  set S := PowerSeries.mk c2 with hS
  have hD : S * (1 - X - X ^ 2) ^ 2 =
      X ^ 0 * S - C 2 * (X ^ 1 * S) - X ^ 2 * S + C 2 * (X ^ 3 * S) + X ^ 4 * S := by
    rw [show (C 2 : PowerSeries ℤ) = 2 by rfl]; ring
  rw [hD]
  simp only [map_sub, map_add, coeff_C_mul, hS, coeff_X_pow_mul_mk]
  rcases Nat.lt_or_ge n 4 with hn | hn
  · interval_cases n <;> simp [c2, Polynomial.coeff_X, Nat.fib_add_two]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    simp only [show 0 ≤ m + 4 from by omega, show 1 ≤ m + 4 from by omega,
      show 2 ≤ m + 4 from by omega, show 3 ≤ m + 4 from by omega,
      show 4 ≤ m + 4 from by omega, if_true,
      show m + 4 - 0 = m + 4 by omega, show m + 4 - 1 = m + 3 by omega,
      show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega,
      show m + 4 - 4 = m by omega]
    have hc : (10 * Polynomial.X : Polynomial ℤ).coeff (m + 4) = 0 := by
      simp [Polynomial.coeff_X]
    rw [Polynomial.coeff_coe, hc]
    simp only [c2, show m + 1 + 1 = m + 2 from rfl, show m + 2 + 1 = m + 3 from rfl,
      show m + 3 + 1 = m + 4 from rfl, show m + 4 + 1 = m + 5 from rfl]
    push_cast
    simp only [fib2, fib3, fib4, fib5]
    ring

theorem M2_closed (n : ℕ) : 5 * M 2 n = c2 n := by
  have h := cancel_D (f := fun n => 5 * M 2 n) (g := c2) 2 (by
    rw [mk_smul, mul_assoc, second_moment_gf, gf_c2]
    simp only [Polynomial.coe_mul, Polynomial.coe_X]
    rw [show ((10 : Polynomial ℤ) : PowerSeries ℤ) = PowerSeries.C 5 * 2 by
      rw [show (10 : Polynomial ℤ) = Polynomial.C 10 by rfl, Polynomial.coe_C]
      rw [show (2 : PowerSeries ℤ) = PowerSeries.C 2 by rfl, ← map_mul]; rfl]
    rw [show ((2 : Polynomial ℤ) : PowerSeries ℤ) = 2 by
      rw [show (2 : Polynomial ℤ) = Polynomial.C 2 by rfl, Polynomial.coe_C]; rfl]
    ring)
  exact congrFun h n

theorem gf_c4 : PowerSeries.mk c4 * (1 - X - X ^ 2) ^ 3 =
    C 25 * ((2 * Polynomial.X + 2 * Polynomial.X ^ 2 + 18 * Polynomial.X ^ 3 - 4 * Polynomial.X ^ 4 : Polynomial ℤ) : PowerSeries ℤ) := by
  ext n
  set S := PowerSeries.mk c4 with hS
  have hD : S * (1 - X - X ^ 2) ^ 3 = (X ^ 0 * S) - C 3 * (X ^ 1 * S) + C 5 * (X ^ 3 * S) - C 3 * (X ^ 5 * S) - (X ^ 6 * S) := by
    rw [show (C 3 : PowerSeries ℤ) = 3 by rfl, show (C 5 : PowerSeries ℤ) = 5 by rfl]; ring
  rw [hD]
  simp only [map_sub, map_add, coeff_C_mul, hS, coeff_X_pow_mul_mk, Polynomial.coeff_coe]
  rcases Nat.lt_or_ge n 6 with hn | hn
  · interval_cases n <;> simp [c4, Polynomial.coeff_X, Polynomial.coeff_X_pow, Nat.fib_add_two]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    simp only [show 0 ≤ m + 6 from by omega, show 1 ≤ m + 6 from by omega, show 3 ≤ m + 6 from by omega, show 5 ≤ m + 6 from by omega, show 6 ≤ m + 6 from by omega, if_true, show m + 6 - 0 = m + 6 by omega, show m + 6 - 1 = m + 5 by omega, show m + 6 - 3 = m + 3 by omega, show m + 6 - 5 = m + 1 by omega, show m + 6 - 6 = m by omega]
    have hc : (2 * Polynomial.X + 2 * Polynomial.X ^ 2 + 18 * Polynomial.X ^ 3 - 4 * Polynomial.X ^ 4 : Polynomial ℤ).coeff (m + 6) = 0 := by
      simp [Polynomial.coeff_X, Polynomial.coeff_X_pow]
    rw [hc]
    simp only [c4, show m + 1 + 1 = m + 2 from rfl, show m + 2 + 1 = m + 3 from rfl, show m + 3 + 1 = m + 4 from rfl, show m + 4 + 1 = m + 5 from rfl, show m + 5 + 1 = m + 6 from rfl, show m + 6 + 1 = m + 7 from rfl]
    push_cast
    simp only [fib2, fib3, fib4, fib5, fib6, fib7]
    ring

theorem M4_closed (n : ℕ) : 25 * M 4 n = c4 n := by
  have h := cancel_D (f := fun n => 25 * M 4 n) (g := c4) 3 (by
    rw [mk_smul, mul_assoc, fourth_moment_gf, gf_c4])
  exact congrFun h n

theorem gf_c6 : PowerSeries.mk c6 * (1 - X - X ^ 2) ^ 4 =
    C 5 * ((2 * Polynomial.X + 8 * Polynomial.X ^ 2 + 130 * Polynomial.X ^ 3 + 40 * Polynomial.X ^ 4
        + 350 * Polynomial.X ^ 5 - 156 * Polynomial.X ^ 6 + 36 * Polynomial.X ^ 7 : Polynomial ℤ) : PowerSeries ℤ) := by
  ext n
  set S := PowerSeries.mk c6 with hS
  have hD : S * (1 - X - X ^ 2) ^ 4 = (X ^ 0 * S) - C 4 * (X ^ 1 * S) + C 2 * (X ^ 2 * S) + C 8 * (X ^ 3 * S) - C 5 * (X ^ 4 * S) - C 8 * (X ^ 5 * S) + C 2 * (X ^ 6 * S) + C 4 * (X ^ 7 * S) + (X ^ 8 * S) := by
    rw [show (C 2 : PowerSeries ℤ) = 2 by rfl, show (C 4 : PowerSeries ℤ) = 4 by rfl, show (C 5 : PowerSeries ℤ) = 5 by rfl, show (C 8 : PowerSeries ℤ) = 8 by rfl]; ring
  rw [hD]
  simp only [map_sub, map_add, coeff_C_mul, hS, coeff_X_pow_mul_mk, Polynomial.coeff_coe]
  rcases Nat.lt_or_ge n 8 with hn | hn
  · interval_cases n <;> simp [c6, Polynomial.coeff_X, Polynomial.coeff_X_pow, Nat.fib_add_two]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    simp only [show 0 ≤ m + 8 from by omega, show 1 ≤ m + 8 from by omega, show 2 ≤ m + 8 from by omega, show 3 ≤ m + 8 from by omega, show 4 ≤ m + 8 from by omega, show 5 ≤ m + 8 from by omega, show 6 ≤ m + 8 from by omega, show 7 ≤ m + 8 from by omega, show 8 ≤ m + 8 from by omega, if_true, show m + 8 - 0 = m + 8 by omega, show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega, show m + 8 - 3 = m + 5 by omega, show m + 8 - 4 = m + 4 by omega, show m + 8 - 5 = m + 3 by omega, show m + 8 - 6 = m + 2 by omega, show m + 8 - 7 = m + 1 by omega, show m + 8 - 8 = m by omega]
    have hc : (2 * Polynomial.X + 8 * Polynomial.X ^ 2 + 130 * Polynomial.X ^ 3 + 40 * Polynomial.X ^ 4
        + 350 * Polynomial.X ^ 5 - 156 * Polynomial.X ^ 6 + 36 * Polynomial.X ^ 7 : Polynomial ℤ).coeff (m + 8) = 0 := by
      simp [Polynomial.coeff_X, Polynomial.coeff_X_pow]
    rw [hc]
    simp only [c6, show m + 1 + 1 = m + 2 from rfl, show m + 2 + 1 = m + 3 from rfl, show m + 3 + 1 = m + 4 from rfl, show m + 4 + 1 = m + 5 from rfl, show m + 5 + 1 = m + 6 from rfl, show m + 6 + 1 = m + 7 from rfl, show m + 7 + 1 = m + 8 from rfl, show m + 8 + 1 = m + 9 from rfl]
    push_cast
    simp only [fib2, fib3, fib4, fib5, fib6, fib7, fib8, fib9]
    ring

theorem M6_closed (n : ℕ) : 5 * M 6 n = c6 n := by
  have h := cancel_D (f := fun n => 5 * M 6 n) (g := c6) 4 (by
    rw [mk_smul, mul_assoc, sixth_moment_gf, gf_c6])
  exact congrFun h n


/-! ## The cumulant slopes -/

open Real Filter Topology
open scoped goldenRatio

/-! ### Polynomial identities (`p` = golden ratio, `x = F_n`, `e = ψ^n`) -/

/-- The remainder polynomial `E2`. -/
noncomputable def E2 (p x e n : ℝ) : ℝ := 2*n*p/5 - 4*n/5 + 4*p/5 - 8/5

lemma key2 (p x e n : ℝ) (hp : p ^ 2 = p + 1) :
    ((4 * n + 4) * x + 2 * n * (p * x + e)) / 5 - ((1 - (2 * p - 1) / 5) * n + (6 - 2 * (2 * p - 1)) / 5) * (x + (p * x + e)) = e * E2 p x e n := by
  unfold E2
  linear_combination (2*n*x/5 + 4*x/5) * hp

/-- The continuous function `F2` of `(v₀, v₁, v₂, v₃, u)`. -/
noncomputable def F2 (z : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  let v0 := z.1; let v1 := z.2.1; let v2 := z.2.2.1; let v3 := z.2.2.2.1; let u := z.2.2.2.2
  (4*φ*v0/5 + 2*φ*v1/5 - 8*v0/5 - 4*v1/5)

/-- The remainder polynomial `E4`. -/
noncomputable def E4 (p x e n : ℝ) : ℝ := -12*e*n^2/25 - 134*e*n*p/25 + 44*e*n/5 - 168*e*p/25 + 288*e/25 - 24*n^2*p*x/25 + 12*n^2*x/25 - 96*n*p*x/25 + 182*n*x/25 - 96*p*x/25 + 216*x/25

lemma key4 (p x e n : ℝ) (hp : p ^ 2 = p + 1) :
    ((60 * n ^ 2 + 36 * n - 24) * x - 22 * n * (p * x + e)) / 25 * (x + (p * x + e)) - 3 * (((4 * n + 4) * x + 2 * n * (p * x + e)) / 5) ^ 2 - ((67 * (2 * p - 1) - 175) / 25 * n + (84 * (2 * p - 1) - 204) / 25) * (x + (p * x + e)) ^ 2 = e * E4 p x e n := by
  unfold E4
  linear_combination (-268*e*n*x/25 - 336*e*x/25 - 12*n^2*x^2/25 - 182*n*x^2/25 + p*(-134*n*x^2/25 - 168*x^2/25) - 216*x^2/25) * hp

/-- The continuous function `F4` of `(v₀, v₁, v₂, v₃, u)`. -/
noncomputable def F4 (z : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  let v0 := z.1; let v1 := z.2.1; let v2 := z.2.2.1; let v3 := z.2.2.2.1; let u := z.2.2.2.2
  (-96*φ*u*v0/25 - 96*φ*u*v1/25 - 24*φ*u*v2/25 - 168*φ*v0^2/25 - 134*φ*v0*v1/25 + 216*u*v0/25 + 182*u*v1/25 + 12*u*v2/25 + 288*v0^2/25 + 44*v0*v1/5 - 12*v0*v2/25)

/-- The remainder polynomial `E6`. -/
noncomputable def E6 (p x e n : ℝ) : ℝ := -72*e^2*n^3/25 + 372*e^2*n^2/25 + 5218*e^2*n*p/25 - 8684*e^2*n/25 + 4136*e^2*p/25 - 6832*e^2/25 - 216*e*n^3*p*x/25 + 48*e*n^3*x/25 + 1116*e*n^2*p*x/25 + 288*e*n^2*x/25 + 5256*e*n*p*x/25 - 1972*e*n*x/5 + 864*e*p*x/5 - 7888*e*x/25 - 24*n^3*p*x^2/5 - 24*n^3*x^2/5 + 1692*n^2*p*x^2/25 + 84*n^2*x^2/25 + 238*n*p*x^2/5 - 4042*n*x^2/25 + 952*p*x^2/25 - 616*x^2/5

lemma key6 (p x e n : ℝ) (hp : p ^ 2 = p + 1) :
    ((72 * n ^ 3 - 132 * n ^ 2 + 16 * n + 40) * x + (-24 * n ^ 3 + 48 * n ^ 2 - 10 * n) * (p * x + e)) / 5 * (x + (p * x + e)) ^ 2 - 15 * (((60 * n ^ 2 + 36 * n - 24) * x - 22 * n * (p * x + e)) / 25) * (((4 * n + 4) * x + 2 * n * (p * x + e)) / 5) * (x + (p * x + e)) + 30 * (((4 * n + 4) * x + 2 * n * (p * x + e)) / 5) ^ 3 - ((6025 - 2609 * (2 * p - 1)) / 25 * n + (4764 - 2068 * (2 * p - 1)) / 25) * (x + (p * x + e)) ^ 3 = e * E6 p x e n := by
  unfold E6
  linear_combination (15654*e^2*n*x/25 + 12408*e^2*x/25 - 216*e*n^3*x^2/25 + 1116*e*n^2*x^2/25 + 4182*e*n*x^2/5 + 16728*e*x^2/25 - 24*n^3*x^3/25 + 132*n^2*x^3/5 + 7546*n*x^3/25 + p^2*(5218*n*x^3/25 + 4136*x^3/25) + p*(15654*e*n*x^2/25 + 12408*e*x^2/25 - 72*n^3*x^3/25 + 372*n^2*x^3/25 + 12188*n*x^3/25 + 9712*x^3/25) + 1192*x^3/5) * hp

/-- The continuous function `F6` of `(v₀, v₁, v₂, v₃, u)`. -/
noncomputable def F6 (z : ℝ × ℝ × ℝ × ℝ × ℝ) : ℝ :=
  let v0 := z.1; let v1 := z.2.1; let v2 := z.2.2.1; let v3 := z.2.2.2.1; let u := z.2.2.2.2
  (952*φ*u^2*v0/25 + 238*φ*u^2*v1/5 + 1692*φ*u^2*v2/25 - 24*φ*u^2*v3/5 + 864*φ*u*v0^2/5 + 5256*φ*u*v0*v1/25 + 1116*φ*u*v0*v2/25 - 216*φ*u*v0*v3/25 + 4136*φ*v0^3/25 + 5218*φ*v0^2*v1/25 - 616*u^2*v0/5 - 4042*u^2*v1/25 + 84*u^2*v2/25 - 24*u^2*v3/5 - 7888*u*v0^2/25 - 1972*u*v0*v1/5 + 288*u*v0*v2/25 + 48*u*v0*v3/25 - 6832*v0^3/25 - 8684*v0^2*v1/25 + 372*v0^2*v2/25 - 72*v0^2*v3/25)

/-! ### Normalised moments and cumulants of the PXP spectral measure -/

/-- `dim_n = |𝒞ₙ|`, the dimension of the PXP Hilbert space. -/
noncomputable def dimR (n : ℕ) : ℝ := Fintype.card (Cfg n)

/-- `m_k(n) = Tr Aₙ^k / dim_n`, the `k`-th moment of the spectral measure. -/
noncomputable def mom (k n : ℕ) : ℝ := (M k n : ℝ) / dimR n

/-- Second cumulant (odd moments vanish for PXP). -/
noncomputable def kappa2 (n : ℕ) : ℝ := mom 2 n
/-- Fourth cumulant `m₄ − 3m₂²` (odd moments vanish). -/
noncomputable def kappa4 (n : ℕ) : ℝ := mom 4 n - 3 * mom 2 n ^ 2
/-- Sixth cumulant `m₆ − 15m₄m₂ + 30m₂³` (odd moments vanish). -/
noncomputable def kappa6 (n : ℕ) : ℝ := mom 6 n - 15 * mom 4 n * mom 2 n + 30 * mom 2 n ^ 3

noncomputable def a2 : ℝ := (5 - √5) / 5
noncomputable def b2 : ℝ := (6 - 2 * √5) / 5
noncomputable def a4 : ℝ := (67 * √5 - 175) / 25
noncomputable def b4 : ℝ := (84 * √5 - 204) / 25
noncomputable def a6 : ℝ := (6025 - 2609 * √5) / 25
noncomputable def b6 : ℝ := (4764 - 2068 * √5) / 25

lemma sqrt5_eq : √5 = 2 * φ - 1 := by unfold goldenRatio; ring

lemma fib_succ_eq (n : ℕ) : (Nat.fib (n + 1) : ℝ) = φ * Nat.fib n + ψ ^ n := by
  linarith [fib_succ_sub_goldenRatio_mul_fib n]

lemma dimR_eq (n : ℕ) : dimR n = Nat.fib n + (φ * Nat.fib n + ψ ^ n) := by
  rw [dimR, APEX.Archive.W097.card_Cfg, Nat.fib_add_two]; push_cast; rw [fib_succ_eq]

lemma dimR_pos (n : ℕ) : 0 < dimR n := by
  rw [dimR, APEX.Archive.W097.card_Cfg]; exact_mod_cast Nat.fib_pos.2 (by omega)

lemma dimR_ge_one (n : ℕ) : 1 ≤ dimR n := by
  rw [dimR, APEX.Archive.W097.card_Cfg]; exact_mod_cast Nat.fib_pos.2 (by omega)

lemma M2r (n : ℕ) : (M 2 n : ℝ) =
    ((4 * n + 4) * Nat.fib n + 2 * n * (φ * Nat.fib n + ψ ^ n)) / 5 := by
  have h : (5 : ℝ) * M 2 n = c2 n := by exact_mod_cast M2_closed n
  rw [c2] at h; push_cast at h; rw [fib_succ_eq] at h; linarith

lemma M4r (n : ℕ) : (M 4 n : ℝ) =
    ((60 * n ^ 2 + 36 * n - 24) * Nat.fib n - 22 * n * (φ * Nat.fib n + ψ ^ n)) / 25 := by
  have h : (25 : ℝ) * M 4 n = c4 n := by exact_mod_cast M4_closed n
  rw [c4] at h; push_cast at h; rw [fib_succ_eq] at h; linarith

lemma M6r (n : ℕ) : (M 6 n : ℝ) = ((72 * n ^ 3 - 132 * n ^ 2 + 16 * n + 40) * Nat.fib n +
    (-24 * n ^ 3 + 48 * n ^ 2 - 10 * n) * (φ * Nat.fib n + ψ ^ n)) / 5 := by
  have h : (5 : ℝ) * M 6 n = c6 n := by exact_mod_cast M6_closed n
  rw [c6] at h; push_cast at h; rw [fib_succ_eq] at h; linarith

/-- **Exact second moment with remainder.** -/
theorem kappa2_exact (n : ℕ) : kappa2 n - (a2 * n + b2) =
    ψ ^ n * E2 φ (Nat.fib n) (ψ ^ n) n / dimR n := by
  have hd := (dimR_pos n).ne'
  have h := key2 φ (Nat.fib n) (ψ ^ n) n goldenRatio_sq
  rw [← dimR_eq] at h
  rw [kappa2, mom, M2r, a2, b2, sqrt5_eq, ← h]
  field_simp

theorem kappa4_exact (n : ℕ) : kappa4 n - (a4 * n + b4) =
    ψ ^ n * E4 φ (Nat.fib n) (ψ ^ n) n / dimR n ^ 2 := by
  have hd := (dimR_pos n).ne'
  have h := key4 φ (Nat.fib n) (ψ ^ n) n goldenRatio_sq
  rw [← dimR_eq] at h
  rw [kappa4, mom, mom, M4r, M2r, a4, b4, sqrt5_eq, ← h]
  field_simp

theorem kappa6_exact (n : ℕ) : kappa6 n - (a6 * n + b6) =
    ψ ^ n * E6 φ (Nat.fib n) (ψ ^ n) n / dimR n ^ 3 := by
  have hd := (dimR_pos n).ne'
  have h := key6 φ (Nat.fib n) (ψ ^ n) n goldenRatio_sq
  rw [← dimR_eq] at h
  rw [kappa6, mom, mom, mom, M6r, M4r, M2r, a6, b6, sqrt5_eq, ← h]
  field_simp

/-! ### Limits -/

/-- `v i n = n^i ψ^n / dim_n`. -/
noncomputable def vv (i n : ℕ) : ℝ := (n : ℝ) ^ i * ψ ^ n / dimR n
/-- `u n = F_n / dim_n`. -/
noncomputable def uu (n : ℕ) : ℝ := (Nat.fib n : ℝ) / dimR n

lemma abs_psi_lt_one : |ψ| < 1 :=
  abs_lt.2 ⟨neg_one_lt_goldenConj, goldenConj_neg.trans one_pos⟩

lemma vv_tendsto (i : ℕ) : Tendsto (vv i) atTop (𝓝 0) := by
  have ht := tendsto_pow_const_mul_const_pow_of_abs_lt_one i abs_psi_lt_one
  have ht' : Tendsto (fun n : ℕ => ‖(n : ℝ) ^ i * ψ ^ n‖) atTop (𝓝 0) := by
    simpa using ht.norm
  refine squeeze_zero_norm (fun n => ?_) ht'
  rw [vv, norm_div, Real.norm_of_nonneg (dimR_pos n).le]
  exact div_le_self (norm_nonneg _) (dimR_ge_one n)

lemma uu_tendsto : Tendsto uu atTop (𝓝 (ψ ^ 2)) := by
  have h1 := tendsto_fib_div_fib_succ_atTop
  have h2 := h1.comp (tendsto_add_atTop_nat 1)
  have h := h1.mul h2
  rw [show -ψ * -ψ = ψ ^ 2 by ring] at h
  refine h.congr (fun n => ?_)
  have hf : (Nat.fib (n + 1) : ℝ) ≠ 0 := by exact_mod_cast (Nat.fib_pos.2 (by omega)).ne'
  simp only [Function.comp, uu, dimR, APEX.Archive.W097.card_Cfg]
  field_simp

lemma tuple_tendsto : Tendsto (fun n => (vv 0 n, vv 1 n, vv 2 n, vv 3 n, uu n)) atTop
    (𝓝 ((0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), ψ ^ 2)) :=
  (vv_tendsto 0).prodMk_nhds ((vv_tendsto 1).prodMk_nhds ((vv_tendsto 2).prodMk_nhds
    ((vv_tendsto 3).prodMk_nhds uu_tendsto)))

lemma kappa2_eq_F (n : ℕ) :
    kappa2 n - (a2 * n + b2) = F2 (vv 0 n, vv 1 n, vv 2 n, vv 3 n, uu n) := by
  rw [kappa2_exact]
  have hd := (dimR_pos n).ne'
  simp only [F2, E2, vv, uu]
  field_simp
  ring

/-- **Exact cumulant asymptotics, order 2.** `κ_2(n) = a_2 n + b_2 + o(1)`. -/
theorem kappa2_asymp : Tendsto (fun n => kappa2 n - (a2 * n + b2)) atTop (𝓝 0) := by
  have hc : Continuous F2 := by unfold F2; fun_prop
  have h := (hc.tendsto _).comp tuple_tendsto
  have h0 : F2 ((0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), ψ ^ 2) = 0 := by simp [F2]
  rw [h0] at h
  exact h.congr (fun n => (kappa2_eq_F n).symm)

/-- The increments of `κ_2` converge to the slope `a_2`. -/
theorem kappa2_slope : Tendsto (fun n => kappa2 (n + 1) - kappa2 n) atTop (𝓝 a2) := by
  have h := (kappa2_asymp.comp (tendsto_add_atTop_nat 1)).sub kappa2_asymp
  have h' := h.add_const a2
  rw [sub_zero, zero_add] at h'
  refine h'.congr (fun n => ?_)
  simp only [Function.comp]
  push_cast
  ring

lemma kappa4_eq_F (n : ℕ) :
    kappa4 n - (a4 * n + b4) = F4 (vv 0 n, vv 1 n, vv 2 n, vv 3 n, uu n) := by
  rw [kappa4_exact]
  have hd := (dimR_pos n).ne'
  simp only [F4, E4, vv, uu]
  field_simp
  ring

/-- **Exact cumulant asymptotics, order 4.** `κ_4(n) = a_4 n + b_4 + o(1)`. -/
theorem kappa4_asymp : Tendsto (fun n => kappa4 n - (a4 * n + b4)) atTop (𝓝 0) := by
  have hc : Continuous F4 := by unfold F4; fun_prop
  have h := (hc.tendsto _).comp tuple_tendsto
  have h0 : F4 ((0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), ψ ^ 2) = 0 := by simp [F4]
  rw [h0] at h
  exact h.congr (fun n => (kappa4_eq_F n).symm)

/-- The increments of `κ_4` converge to the slope `a_4`. -/
theorem kappa4_slope : Tendsto (fun n => kappa4 (n + 1) - kappa4 n) atTop (𝓝 a4) := by
  have h := (kappa4_asymp.comp (tendsto_add_atTop_nat 1)).sub kappa4_asymp
  have h' := h.add_const a4
  rw [sub_zero, zero_add] at h'
  refine h'.congr (fun n => ?_)
  simp only [Function.comp]
  push_cast
  ring

lemma kappa6_eq_F (n : ℕ) :
    kappa6 n - (a6 * n + b6) = F6 (vv 0 n, vv 1 n, vv 2 n, vv 3 n, uu n) := by
  rw [kappa6_exact]
  have hd := (dimR_pos n).ne'
  simp only [F6, E6, vv, uu]
  field_simp
  ring

/-- **Exact cumulant asymptotics, order 6.** `κ_6(n) = a_6 n + b_6 + o(1)`. -/
theorem kappa6_asymp : Tendsto (fun n => kappa6 n - (a6 * n + b6)) atTop (𝓝 0) := by
  have hc : Continuous F6 := by unfold F6; fun_prop
  have h := (hc.tendsto _).comp tuple_tendsto
  have h0 : F6 ((0 : ℝ), (0 : ℝ), (0 : ℝ), (0 : ℝ), ψ ^ 2) = 0 := by simp [F6]
  rw [h0] at h
  exact h.congr (fun n => (kappa6_eq_F n).symm)

/-- The increments of `κ_6` converge to the slope `a_6`. -/
theorem kappa6_slope : Tendsto (fun n => kappa6 (n + 1) - kappa6 n) atTop (𝓝 a6) := by
  have h := (kappa6_asymp.comp (tendsto_add_atTop_nat 1)).sub kappa6_asymp
  have h' := h.add_const a6
  rw [sub_zero, zero_add] at h'
  refine h'.congr (fun n => ?_)
  simp only [Function.comp]
  push_cast
  ring

end APEX.Transfer.UniversalLaw

