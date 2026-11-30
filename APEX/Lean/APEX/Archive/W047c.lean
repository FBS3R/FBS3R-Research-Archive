import APEX.Archive.W047b
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.Hermitian

/-!
# FBS3R-W047#3 — admissible witnesses (`0 ≤ K ≤ I`)

Follow-up to `APEX.Archive.W047b` (whose witnesses `η = q = 1` are not positive contractions).
* `quad_bounds`: if `K i i = 1/2` and the off-diagonal moduli are `≤ c` with `(d−1)c ≤ 1/2`, then
  `0 ≤ Re(v* K v) ≤ ‖v‖²` for all `v` (a Gershgorin-type bound).
* `contraction_of_bounds`: for Hermitian `K` this gives `K.PosSemidef ∧ (1 − K).PosSemidef`.
* `Kd_admissible`: `Kd n (1/2) (1/(n+2)) Φ` (where `d = n+3`; diagonal `1/2`; off-diagonal moduli
  `1/(2(d−1))`) satisfies `0 ≤ K ≤ I` for every `Φ`.
* `no_scalar_visibility_admissible`: for every `d ≥ 3` there are Hermitian `K, K'` with
  `0 ≤ K, K' ≤ I`, equal diagonals and equal entrywise moduli that are not diagonal-unitary
  gauge equivalent (`Φ = 0` versus `Φ = π`).
-/

namespace APEX.Archive.W047c

open Complex Matrix APEX.Archive.W047b
open scoped ComplexOrder

/-- Gershgorin-type quadratic-form bounds: diagonal `1/2`, off-diagonal moduli `≤ c` with
`(d−1)c ≤ 1/2` give `0 ≤ Re v*Kv ≤ ‖v‖²`. -/
theorem quad_bounds {d : ℕ} (K : Matrix (Fin d) (Fin d) ℂ) (hdiag : ∀ i, K i i = 1 / 2)
    (c : ℝ) (_hc0 : 0 ≤ c) (hc : ((d : ℝ) - 1) * c ≤ 1 / 2)
    (hoff : ∀ i j, i ≠ j → ‖K i j‖ ≤ c) (v : Fin d → ℂ) :
    0 ≤ (star v ⬝ᵥ (K *ᵥ v)).re ∧ (star v ⬝ᵥ (K *ᵥ v)).re ≤ (star v ⬝ᵥ v).re := by
  set E : Matrix (Fin d) (Fin d) ℂ := fun i j => if i = j then 0 else K i j with hEdef
  have hK : K = (1 / 2 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) + E := by
    ext i j
    by_cases h : i = j
    · subst h
      show K i i = ((1 / 2 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) i i + E i i
      simp [E, hdiag]
    · show K i j = ((1 / 2 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) i j + E i j
      simp [E, h, Matrix.one_apply_ne h]
  have hE : ∀ i j, ‖E i j‖ ≤ if i = j then 0 else c := by
    intro i j
    by_cases h : i = j
    · simp [E, h]
    · simp only [E, h, ite_false]; exact hoff i j h
  have hsumite : ∀ i : Fin d, ∑ j : Fin d, (if i = j then (0 : ℝ) else c) = ((d : ℝ) - 1) * c := by
    intro i
    have : ∀ j : Fin d, (if i = j then (0 : ℝ) else c) = c - (if i = j then c else 0) := by
      intro j; split_ifs <;> ring
    simp only [this, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  have row : ∀ i, ∑ j, ‖E i j‖ ≤ 1 / 2 := fun i =>
    (Finset.sum_le_sum fun j _ => hE i j).trans ((hsumite i).le.trans hc)
  have col : ∀ j, ∑ i, ‖E i j‖ ≤ 1 / 2 := by
    intro j
    refine (Finset.sum_le_sum fun i _ => hE i j).trans ?_
    have : ∀ i : Fin d, (if i = j then (0 : ℝ) else c) = (if j = i then 0 else c) := by
      intro i; by_cases h : i = j
      · simp [h]
      · simp [h, Ne.symm h]
    simp only [this]
    exact (hsumite j).le.trans hc
  set a : Fin d → ℝ := fun i => ‖v i‖
  have hP : (star v ⬝ᵥ v).re = ∑ i, a i ^ 2 := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.re_sum, a]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.ofReal_pow, Complex.ofReal_re]
  have hQ : star v ⬝ᵥ (K *ᵥ v) = (1 / 2 : ℂ) * (star v ⬝ᵥ v) + star v ⬝ᵥ (E *ᵥ v) := by
    rw [hK, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul]
  have hR : |(star v ⬝ᵥ (E *ᵥ v)).re| ≤ 1 / 2 * ∑ i, a i ^ 2 := by
    refine (Complex.abs_re_le_norm _).trans ?_
    have h1 : ‖star v ⬝ᵥ (E *ᵥ v)‖ ≤ ∑ i, ∑ j, ‖E i j‖ * (a i * a j) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_mul, Pi.star_apply, norm_star]
      show ‖v i‖ * ‖∑ j, E i j * v j‖ ≤ _
      refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => le_of_eq ?_
      rw [norm_mul]; simp only [a]; ring
    have h2 : ∑ i, ∑ j, ‖E i j‖ * (a i * a j) ≤ ∑ i, ∑ j, ‖E i j‖ * ((a i ^ 2 + a j ^ 2) / 2) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (a i - a j)]) (norm_nonneg _)
    have h3 : ∑ i, ∑ j, ‖E i j‖ * ((a i ^ 2 + a j ^ 2) / 2)
        = 1 / 2 * (∑ i, a i ^ 2 * ∑ j, ‖E i j‖) + 1 / 2 * (∑ j, a j ^ 2 * ∑ i, ‖E i j‖) := by
      have e : ∀ i j, ‖E i j‖ * ((a i ^ 2 + a j ^ 2) / 2)
          = 1 / 2 * (a i ^ 2 * ‖E i j‖) + 1 / 2 * (a j ^ 2 * ‖E i j‖) := by intro i j; ring
      simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [Finset.sum_comm (f := fun i j => a j ^ 2 * ‖E i j‖)]
      simp only [Finset.mul_sum]
    have h4 : ∑ i, a i ^ 2 * ∑ j, ‖E i j‖ ≤ ∑ i, a i ^ 2 * (1 / 2) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (row i) (sq_nonneg _)
    have h5 : ∑ j, a j ^ 2 * ∑ i, ‖E i j‖ ≤ ∑ j, a j ^ 2 * (1 / 2) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (col j) (sq_nonneg _)
    rw [← Finset.sum_mul] at h4 h5
    linarith
  have hre : (star v ⬝ᵥ (K *ᵥ v)).re = 1 / 2 * ∑ i, a i ^ 2 + (star v ⬝ᵥ (E *ᵥ v)).re := by
    rw [hQ, Complex.add_re, ← hP]
    simp [Complex.mul_re]
  rw [hre, hP]
  constructor <;> linarith [abs_le.1 hR]

/-- `0 ≤ K ≤ I` (both as `Matrix.PosSemidef`) for a Hermitian `K` satisfying `quad_bounds`. -/
theorem contraction_of_bounds {d : ℕ} (K : Matrix (Fin d) (Fin d) ℂ) (hH : K.IsHermitian)
    (hdiag : ∀ i, K i i = 1 / 2) (c : ℝ) (hc0 : 0 ≤ c) (hc : ((d : ℝ) - 1) * c ≤ 1 / 2)
    (hoff : ∀ i j, i ≠ j → ‖K i j‖ ≤ c) :
    K.PosSemidef ∧ (1 - K).PosSemidef := by
  have hH' : (1 - K).IsHermitian := Matrix.isHermitian_one.sub hH
  constructor
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun v => ?_
    rw [Complex.nonneg_iff]
    refine ⟨(quad_bounds K hdiag c hc0 hc hoff v).1, ?_⟩
    have := hH.im_star_dotProduct_mulVec_self v
    simpa using this.symm
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH' fun v => ?_
    rw [Complex.nonneg_iff]
    refine ⟨?_, ?_⟩
    · rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re]
      linarith [(quad_bounds K hdiag c hc0 hc hoff v).2]
    · have := hH'.im_star_dotProduct_mulVec_self v
      simpa using this.symm

/-- Admissible parameters: `η = 1/2`, `q = 1/(d−1)` (`d = n + 3`), so off-diagonal moduli are
`1/(2(d−1))`. -/
theorem Kd_admissible (n : ℕ) (Φ : ℝ) :
    (Kd n (1 / 2) (1 / (n + 2)) Φ).PosSemidef ∧ (1 - Kd n (1 / 2) (1 / (n + 2)) Φ).PosSemidef := by
  have hn : (0 : ℝ) < n + 2 := by positivity
  refine contraction_of_bounds _ (Kd_hermitian _ _ _ _) (fun i => by simp [Kd]) (1 / (2 * (n + 2)))
    (by positivity) ?_ ?_
  · push_cast
    rw [show ((n : ℝ) + 3 - 1) = n + 2 by ring]
    field_simp
    rfl
  · intro i j hij
    have hC : ‖((n : ℂ) + 2)‖ = (n : ℝ) + 2 := by
      rw [show ((n : ℂ) + 2) = (((n : ℝ) + 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg hn.le]
    have hR : ‖((n : ℝ) + 2)‖ = (n : ℝ) + 2 := Real.norm_of_nonneg hn.le
    unfold Kd
    simp only [hij, ite_false]
    split_ifs
    · rw [norm_mul, norm_exp_neg, mul_one]
      simp [hC]; rw [mul_comm]
    · rw [norm_mul, norm_exp_ofReal_mul_I, mul_one]
      simp [hC]; rw [mul_comm]
    · simp [hC]; rw [mul_comm]

/-- **Prop. 12 of W047 with admissible kernels** (`0 ≤ K ≤ I`), every `d ≥ 3`: there are
Hermitian `K, K'` with `0 ≤ K ≤ I`, `0 ≤ K' ≤ I`, equal diagonals and equal entrywise moduli,
which are not related by any diagonal-unitary gauge. -/
theorem no_scalar_visibility_admissible (d : ℕ) (hd : 3 ≤ d) :
    ∃ K K' : Matrix (Fin d) (Fin d) ℂ, K.IsHermitian ∧ K'.IsHermitian ∧
      K.PosSemidef ∧ (1 - K).PosSemidef ∧ K'.PosSemidef ∧ (1 - K').PosSemidef ∧
      (∀ i, K i i = K' i i) ∧ (∀ i j, ‖K i j‖ = ‖K' i j‖) ∧
      ¬ ∃ u : Fin d → ℂ, (∀ i, ‖u i‖ = 1) ∧ ∀ i j, K' i j = u i * K i j * star (u j) := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 3 := ⟨d - 3, by omega⟩
  have hq : (1 / ((n : ℝ) + 2)) ≠ 0 := by positivity
  obtain ⟨h1, h2, h3, h4, h5⟩ := no_scalar_visibility n (1 / 2) (1 / (n + 2)) 0 Real.pi
    (by norm_num) hq (by rw [Complex.exp_pi_mul_I]; simp; norm_num)
  exact ⟨_, _, h1, h2, (Kd_admissible n 0).1, (Kd_admissible n 0).2,
    (Kd_admissible n Real.pi).1, (Kd_admissible n Real.pi).2, h3, h4, h5⟩

end APEX.Archive.W047c

