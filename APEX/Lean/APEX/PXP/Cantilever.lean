/-
# The PXP top-coefficient EGF is governed by the cantilever-beam function `1 + cos s cosh s`

Notation: `c_m = chainCount m` (`APEX.PXP.TopCoefficient`), `P_m.coeff (3m-2) = (-1)^(m-1) c_m`
(`APEX-PXP-8`), and the chain EGF `egfLHS = ∑_{m ≥ 1} c_m s^{2m}/(2m)!` with the identity
`egfLHS · (cosh(s/2)cos(s/2) - sinh(s/2)sin(s/2)) = 2s sinh(s/2)cos(s/2)` (`APEX-PXP-12`,
`APEX.PXP.ChainEGF.egfLHS_mul_den`).

## Proved here
* `beamDen_eq`: `1 + cos s cosh s = 2 (cosh(s/2)cos(s/2) - sinh(s/2)sin(s/2))
  (cosh(s/2)cos(s/2) + sinh(s/2)sin(s/2))` (formal power series over `ℚ`).
* `cantilever_egf`: **beam form of the chain EGF**
  `(∑_{m≥1} c_m s^{2m}/(2m)!) · (1 + cos s cosh s) = s (sinh s - sin s + sin s cosh s + cos s sinh s)`.
  `1 + cos β cosh β = 0` is the frequency equation of the clamped–free (cantilever)
  Euler–Bernoulli beam; its first root is `β₁ = 1.8751…`.
* `coeff_beamDen`, `coeff_beamNum`: the integer coefficient patterns
  `1 + cos s cosh s = 2 + ∑_{j ≥ 1} (-4)^j s^{4j}/(4j)!`,
  `sinh s - sin s + sin s cosh s + cos s sinh s = ∑_j 2(-4)^j s^{4j+1}/(4j+1)! + ∑_j 2 s^{4j+3}/(4j+3)!`.
* `beam_recurrence`: for every `m ≥ 1`,
  `2 c_m + ∑_{1 ≤ j ≤ m/2} (-4)^j C(2m,4j) c_{m-2j} = 4m · (if m odd then (-4)^((m-1)/2) else 1)`.
  This is an integer recurrence that reaches back only in steps of two.

The proofs map `ℚ⟦X⟧` into `ℂ⟦X⟧`, write every trigonometric and hyperbolic series as a
combination of exponentials `E a = exp(a s)`, and use `E a * E b = E (a + b)`.
-/
import APEX.PXP.ChainEGFAll

namespace APEX.PXP.Cantilever

open PowerSeries Complex Finset APEX.PXP.ChainEGF APEX.PXP.TopCoefficient

set_option linter.deprecated false

/-! ### The series -/

/-- `cosh s`. -/
noncomputable def coshF : ℚ⟦X⟧ := C (1 / 2 : ℚ) * (exp ℚ + rescale (-1 : ℚ) (exp ℚ))
/-- `sinh s`. -/
noncomputable def sinhF : ℚ⟦X⟧ := C (1 / 2 : ℚ) * (exp ℚ - rescale (-1 : ℚ) (exp ℚ))
/-- The cantilever (clamped–free beam) characteristic function `1 + cos s cosh s`. -/
noncomputable def beamDen : ℚ⟦X⟧ := 1 + cos ℚ * coshF
/-- `sinh s - sin s + sin s cosh s + cos s sinh s`. -/
noncomputable def beamNum : ℚ⟦X⟧ := sinhF - sin ℚ + sin ℚ * coshF + cos ℚ * sinhF
/-- The companion factor `cosh(s/2)cos(s/2) + sinh(s/2)sin(s/2)`. -/
noncomputable def egfDen2 : ℚ⟦X⟧ := coshH * cosH + sinhH * sinH

/-! ### Exponentials over `ℂ` -/

/-- The embedding `ℚ⟦X⟧ → ℂ⟦X⟧`. -/
noncomputable abbrev φ : ℚ⟦X⟧ →+* ℂ⟦X⟧ := map (algebraMap ℚ ℂ)

/-- `E a = exp(a s)`. -/
noncomputable def E (a : ℂ) : ℂ⟦X⟧ := rescale a (exp ℂ)

lemma φ_injective : Function.Injective φ :=
  map_injective _ (algebraMap ℚ ℂ).injective

lemma CE_mul (a b c d : ℂ) : (C a * E b) * (C c * E d) = C (a * c) * E (b + d) := by
  rw [map_mul, E, E, E, ← exp_mul_exp_eq_exp_add]; ring

lemma coeff_CE (a b : ℂ) (n : ℕ) :
    coeff n (C a * E b) = a * b ^ n / (n.factorial : ℂ) := by
  rw [coeff_C_mul, E, coeff_rescale, coeff_exp]
  simp [div_eq_mul_inv, mul_assoc]

lemma φ_rescale (q : ℚ) (f : ℚ⟦X⟧) : φ (rescale q f) = rescale (q : ℂ) (φ f) := by
  ext n
  simp [coeff_rescale, coeff_map]

lemma φ_exp : φ (exp ℚ) = E 1 := by
  rw [E, rescale_one, RingHom.id_apply, map_exp]

lemma φ_rexp (q : ℚ) : φ (rescale q (exp ℚ)) = E q := by
  rw [φ_rescale, map_exp, E]

lemma φ_C (q : ℚ) : φ (C q) = C (q : ℂ) := by
  rw [map_C]; rfl

lemma I_pow_even (k : ℕ) : I ^ (2 * k) = (-1) ^ k := by
  rw [pow_mul, I_sq]

lemma neg_I_pow_even (k : ℕ) : (-I) ^ (2 * k) = (-1) ^ k := by
  rw [pow_mul, neg_sq, I_sq]

lemma φ_cos : φ (cos ℚ) = C (1 / 2 : ℂ) * E I + C (1 / 2 : ℂ) * E (-I) := by
  ext n
  rw [coeff_map, map_add, coeff_CE, coeff_CE, PowerSeries.cos, coeff_mk]
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [if_pos ⟨k, by ring⟩, I_pow_even, neg_I_pow_even, show 2 * k / 2 = k by omega]
    simp only [Algebra.algebraMap_self, map_div₀, map_pow, map_neg, map_one,
      map_natCast]
    field_simp
    ring
  · rw [if_neg (Nat.not_even_iff_odd.2 ⟨k, rfl⟩), pow_succ, pow_succ, I_pow_even,
      neg_I_pow_even]
    simp
    ring

lemma φ_sin : φ (sin ℚ) = C (-I / 2) * E I + C (I / 2) * E (-I) := by
  ext n
  rw [coeff_map, map_add, coeff_CE, coeff_CE, PowerSeries.sin, coeff_mk]
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [if_pos ⟨k, by ring⟩, I_pow_even, neg_I_pow_even]
    simp
    ring
  · rw [if_neg (Nat.not_even_iff_odd.2 ⟨k, rfl⟩), pow_succ, pow_succ, I_pow_even,
      neg_I_pow_even, show (2 * k + 1) / 2 = k by omega]
    simp only [Algebra.algebraMap_self, map_div₀, map_pow, map_neg, map_one,
      map_natCast]
    field_simp
    ring_nf
    rw [I_sq]
    ring

lemma rescale_C' (a c : ℂ) : rescale a (C c) = C c := by
  ext n
  simp only [coeff_rescale, coeff_C]
  split_ifs with h <;> simp [h]

lemma E_rescale (q : ℚ) (a : ℂ) : rescale (q : ℂ) (E a) = E (a * q) := by
  rw [E, E, rescale_rescale]

lemma φ_cosH : φ cosH = C (1 / 2 : ℂ) * E (I * (1 / 2 : ℚ)) + C (1 / 2 : ℂ) * E (-I * (1 / 2 : ℚ)) := by
  rw [cosH, φ_rescale, φ_cos, map_add, map_mul, map_mul,
    E_rescale, E_rescale]
  simp only [rescale_C']

lemma φ_sinH : φ sinH = C (-I / 2) * E (I * (1 / 2 : ℚ)) + C (I / 2) * E (-I * (1 / 2 : ℚ)) := by
  rw [sinH, φ_rescale, φ_sin, map_add, map_mul, map_mul,
    E_rescale, E_rescale]
  simp only [rescale_C']

lemma φ_coshH : φ coshH = C (1 / 2 : ℂ) * E ((1 / 2 : ℚ)) + C (1 / 2 : ℂ) * E ((-1 / 2 : ℚ)) := by
  rw [coshH, map_mul, map_add, φ_C, φ_rexp, φ_rexp, mul_add]; push_cast; rfl

lemma φ_sinhH : φ sinhH = C (1 / 2 : ℂ) * E ((1 / 2 : ℚ)) + C (-1 / 2 : ℂ) * E ((-1 / 2 : ℚ)) := by
  rw [sinhH, map_mul, map_sub, φ_C, φ_rexp, φ_rexp, mul_sub, sub_eq_add_neg, ← neg_mul,
    ← map_neg]; push_cast; ring_nf

lemma φ_coshF : φ coshF = C (1 / 2 : ℂ) * E 1 + C (1 / 2 : ℂ) * E (-1) := by
  rw [coshF, map_mul, map_add, φ_C, φ_exp, φ_rexp, mul_add]; push_cast; rfl

lemma φ_sinhF : φ sinhF = C (1 / 2 : ℂ) * E 1 + C (-1 / 2 : ℂ) * E (-1) := by
  rw [sinhF, map_mul, map_sub, φ_C, φ_exp, φ_rexp, mul_sub, sub_eq_add_neg, ← neg_mul,
    ← map_neg]; push_cast; ring_nf

lemma one_eq_CE : (1 : ℂ⟦X⟧) = C 1 * E 0 := by
  rw [map_one, one_mul, E, rescale_zero_apply, constantCoeff_exp, map_one]

lemma C_CE (a c d : ℂ) : C a * (C c * E d) = C (a * c) * E d := by
  rw [map_mul]; ring

/-- Normalisation tactic: push into exponentials, take coefficients, and compare. -/
macro "exp_normalize" : tactic => `(tactic| (
  simp only [mul_add, add_mul, mul_sub, sub_mul, CE_mul, C_CE]
  ext n
  simp only [map_add, map_sub, coeff_CE]
  push_cast
  ring_nf
  try simp only [I_sq, I_pow_four, show I ^ 3 = -I by rw [pow_succ, I_sq]; ring]
  try ring_nf))

/-- **Factorisation of the beam function**:
`1 + cos s cosh s = 2 (cosh(s/2)cos(s/2) - sinh(s/2)sin(s/2)) (cosh(s/2)cos(s/2) + sinh(s/2)sin(s/2))`. -/
theorem beamDen_eq : beamDen = C (2 : ℚ) * egfDen * egfDen2 := by
  apply φ_injective
  simp only [beamDen, egfDen, egfDen2, map_add, map_sub, map_mul, map_one, φ_C, φ_cos,
    φ_coshF, φ_cosH, φ_sinH, φ_coshH, φ_sinhH]
  rw [one_eq_CE]
  exp_normalize

lemma num_core : C (2 : ℚ) * sinhH * cosH * (C (2 : ℚ) * egfDen2) = beamNum := by
  apply φ_injective
  simp only [beamNum, egfDen2, map_add, map_sub, map_mul, φ_C, φ_cos, φ_sin,
    φ_coshF, φ_sinhF, φ_cosH, φ_sinH, φ_coshH, φ_sinhH]
  exp_normalize

/-- **Beam form of the PXP chain EGF** (all `m`):
`(∑_{m≥1} c_m s^{2m}/(2m)!) · (1 + cos s cosh s) = s (sinh s - sin s + sin s cosh s + cos s sinh s)`. -/
theorem cantilever_egf : egfLHS * beamDen = X * beamNum := by
  rw [beamDen_eq, ← num_core]
  calc egfLHS * (C (2 : ℚ) * egfDen * egfDen2)
      = (egfLHS * egfDen) * (C (2 : ℚ) * egfDen2) := by ring
    _ = X * (C (2 : ℚ) * sinhH * cosH * (C (2 : ℚ) * egfDen2)) := by
      rw [egfLHS_mul_den, egfNum]; ring

/-! ### Integer coefficient patterns -/

/-- `n! ·` coefficient of `1 + cos s cosh s`: `2, 0, 0, 0, -4, 0, 0, 0, 16, …`. -/
def bD (n : ℕ) : ℤ := if n = 0 then 2 else if n % 4 = 0 then (-4) ^ (n / 4) else 0

/-- `k! ·` coefficient of `sinh s - sin s + sin s cosh s + cos s sinh s`:
`2(-4)^j` at `k = 4j+1`, `2` at `k = 4j+3`, else `0`. -/
def bN (k : ℕ) : ℤ := if k % 4 = 1 then 2 * (-4) ^ (k / 4) else if k % 4 = 3 then 2 else 0

lemma sq_I_add_one : (I + 1) ^ 2 = 2 * I := by ring_nf; rw [I_sq]; ring
lemma sq_negI_add_one : (-I + 1) ^ 2 = -2 * I := by ring_nf; rw [I_sq]; ring
lemma sq_I_add_neg_one : (I + -1) ^ 2 = -2 * I := by ring_nf; rw [I_sq]; ring
lemma sq_negI_add_neg_one : (-I + -1) ^ 2 = 2 * I := by ring_nf; rw [I_sq]; ring
lemma four_pow (b : ℂ) (h : b ^ 2 = 2 * I ∨ b ^ 2 = -2 * I) : b ^ 4 = -4 := by
  rw [show b ^ 4 = (b ^ 2) ^ 2 by ring]
  rcases h with h | h <;> rw [h] <;> ring_nf <;> rw [I_sq] <;> ring
lemma p4a : (I + 1) ^ 4 = -4 := four_pow _ (Or.inl sq_I_add_one)
lemma p4b : (-I + 1) ^ 4 = -4 := four_pow _ (Or.inr sq_negI_add_one)
lemma p4c : (I + -1) ^ 4 = -4 := four_pow _ (Or.inr sq_I_add_neg_one)
lemma p4d : (-I + -1) ^ 4 = -4 := four_pow _ (Or.inl sq_negI_add_neg_one)

lemma pow_four_mul_add (b : ℂ) (j r : ℕ) : b ^ (4 * j + r) = (b ^ 4) ^ j * b ^ r := by
  rw [pow_add, pow_mul]

lemma coeff_φ (f : ℚ⟦X⟧) (n : ℕ) : coeff n (φ f) = ((coeff n f : ℚ) : ℂ) := by
  rw [coeff_map]; rfl

theorem coeff_beamDen (n : ℕ) : coeff n beamDen = (bD n : ℚ) / (n.factorial : ℚ) := by
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  apply (algebraMap ℚ ℂ).injective
  rw [← coeff_map]
  simp only [beamDen, map_add, map_mul, map_one, φ_cos, φ_coshF]
  rw [one_eq_CE]
  simp only [mul_add, add_mul, CE_mul, map_add, coeff_CE]
  obtain ⟨j, r, hr, rfl⟩ : ∃ j r, r < 4 ∧ n = 4 * j + r :=
    ⟨n / 4, n % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 4).symm⟩
  simp only [pow_four_mul_add, p4a, p4b, p4c, p4d]
  rw [map_div₀, map_intCast, map_natCast]
  field_simp
  interval_cases r <;> rcases Nat.eq_zero_or_pos j with rfl | hj
  all_goals simp only [bD]
  all_goals norm_num
  all_goals first
    | (simp only [if_neg hj.ne', zero_pow hj.ne']; ring1)
    | ring1
    | (ring_nf; rw [I_sq]; ring1)

lemma p4e : (-1 : ℂ) ^ 4 = 1 := by norm_num
lemma p4f : (-I) ^ 4 = 1 := by rw [neg_pow, I_pow_four]; norm_num

theorem coeff_beamNum (n : ℕ) : coeff n beamNum = (bN n : ℚ) / (n.factorial : ℚ) := by
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  apply (algebraMap ℚ ℂ).injective
  rw [← coeff_map]
  simp only [beamNum, map_add, map_sub, map_mul, φ_cos, φ_sin, φ_coshF, φ_sinhF]
  simp only [mul_add, add_mul, CE_mul, map_add, coeff_CE]
  obtain ⟨j, r, hr, rfl⟩ : ∃ j r, r < 4 ∧ n = 4 * j + r :=
    ⟨n / 4, n % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod n 4).symm⟩
  simp only [pow_four_mul_add, p4a, p4b, p4c, p4d, p4e, p4f, I_pow_four, one_pow]
  rw [map_div₀, map_intCast, map_natCast]
  field_simp
  interval_cases r
  all_goals simp only [bN]
  all_goals norm_num
  all_goals (try rw [show (4 * j + 1) / 4 = j by omega])
  all_goals ring_nf
  all_goals simp only [I_sq, I_pow_four]
  all_goals ring_nf

/-! ### The integer recurrence -/

/-- **Beam recurrence for the PXP chain counts** (all `m ≥ 1`, written with `m + 1`):
`∑_{l ≤ m+1} C(2m+2, 2l) c_l bD(2m+2-2l) = (2m+2) bN(2m+1)`, i.e.
`2 c_M + ∑_{j ≥ 1} (-4)^j C(2M,4j) c_{M-2j} = 2M bN(2M-1)` with `M = m + 1`. -/
theorem beam_convolution (m : ℕ) :
    ∑ l ∈ range (m + 2), ((2 * (m + 1)).choose (2 * l) : ℤ) * (chainCount l : ℤ) *
      bD (2 * (m + 1) - 2 * l) = (2 * (m + 1) : ℤ) * bN (2 * m + 1) := by
  have h := congrArg (coeff (2 * (m + 1))) cantilever_egf
  rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, coeff_succ_X_mul, coeff_beamNum,
    coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ,
    show 2 * m + 1 + 1 = 2 * (m + 1) by ring, sum_range_even_odd'] at h
  have hodd : ∑ j ∈ range (m + 1), coeff (2 * j + 1) egfLHS *
      coeff (2 * (m + 1) - (2 * j + 1)) beamDen = 0 :=
    sum_eq_zero (fun j _ => by rw [coeff_egfLHS_odd, zero_mul])
  simp only at hodd h
  rw [hodd, add_zero, ← sum_range_succ (fun l => coeff (2 * l) egfLHS *
      coeff (2 * (m + 1) - 2 * l) beamDen)] at h
  simp only [coeff_egfLHS_even, coeff_beamDen] at h
  apply Int.cast_injective (α := ℚ)
  push_cast
  have hF : ((2 * (m + 1)).factorial : ℚ) = (2 * (m + 1) : ℚ) * (2 * m + 1).factorial := by
    rw [show 2 * (m + 1) = (2 * m + 1) + 1 by ring, Nat.factorial_succ]; push_cast; ring
  have hF' : ((2 * m + 1).factorial : ℚ) ≠ 0 := by positivity
  have key : ∀ l ∈ range (m + 2),
      ((2 * (m + 1)).choose (2 * l) : ℚ) * (chainCount l : ℚ) * (bD (2 * (m + 1) - 2 * l) : ℚ) =
      ((2 * (m + 1)).factorial : ℚ) * ((chainCount l : ℚ) / ((2 * l).factorial : ℚ) *
        ((bD (2 * (m + 1) - 2 * l) : ℚ) / ((2 * (m + 1) - 2 * l).factorial : ℚ))) := by
    intro l hl
    have hl' : 2 * l ≤ 2 * (m + 1) := by have := mem_range.1 hl; omega
    rw [Nat.cast_choose ℚ hl']
    have h1 : ((2 * l).factorial : ℚ) ≠ 0 := by positivity
    have h2 : ((2 * (m + 1) - 2 * l).factorial : ℚ) ≠ 0 := by positivity
    field_simp
  rw [sum_congr rfl key, ← mul_sum, h, hF]
  field_simp

lemma bN_odd (m : ℕ) : bN (2 * m + 1) = if Even m then 2 * (-4) ^ (m / 2) else 2 := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
  · rw [if_pos ⟨k, by ring⟩, bN, if_pos (by omega), show (2 * (2 * k) + 1) / 4 = k by omega,
      show 2 * k / 2 = k by omega]
  · rw [if_neg (Nat.not_even_iff_odd.2 ⟨k, rfl⟩), bN, if_neg (by omega), if_pos (by omega)]

/-- **Beam recurrence, explicit right side**: for `M = m + 1 ≥ 1`,
`∑_{l ≤ M} C(2M,2l) c_l bD(2M-2l) = 4M (-4)^((M-1)/2)` for odd `M` and `= 4M` for even `M`. -/
theorem beam_recurrence (m : ℕ) :
    ∑ l ∈ range (m + 2), ((2 * (m + 1)).choose (2 * l) : ℤ) * (chainCount l : ℤ) *
      bD (2 * (m + 1) - 2 * l) =
      4 * (m + 1 : ℤ) * (if Even m then (-4) ^ (m / 2) else 1) := by
  rw [beam_convolution, bN_odd]
  split_ifs <;> ring

end APEX.PXP.Cantilever
