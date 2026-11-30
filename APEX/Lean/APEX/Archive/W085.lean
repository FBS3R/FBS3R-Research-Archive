import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# FBS3R-W085 (2026-09-22), *Geometric Reduction, Killing-Response Reconstruction, and Spectral
Tomography for Navier–Stokes Flow on the Round Three-Sphere*, Section V

Audit claim `FBS3R-W085#3` (Thm V.3: Parseval Killing-response frame
`Σ_{τ,a} (R^τ_a)* R^τ_a = I_H`; two orthonormal same-chirality probes determine the field;
conditioning bounds), formalised in the **explicit finite-dimensional Killing–Beltrami shell
model** (the route fixed in the closure plan): the signed shell `E_{k,σ}` is modelled as
`V_{j₊} ⊗ V_{j₋}` with `j_τ = (k+1+τσ)/2` (index type `Idx k σ`, `card = (k+1)(k+3)`,
`card_Idx`), `su(2)_τ` acts by explicit spin matrices (`Jp` ladder with `A_n = √((N−1−n)(n+1))`,
`J1 = (J₊+J₋)/2`, `J2 = (J₊−J₋)/(2i)`, `J3 = diag m`) on its own tensor factor (`Jsh`), and the
response operators are `T^τ_a = θ_τ · i J^τ_a` with `θ_τ = (1 − 2τσ/(k+2))/(R√V_R)`,
`V_R = 2π²R³` (this encodes the paper's KB lemma `2Q(K,v) = (1−2τσ/(k+2))[K,v]` and the
normalisation of the Killing basis), `A = κ_k = k(k+4)/R²` on the shell, and
`R^τ_a = √(2V_R/κ_k) T^τ_a`. Signs: `true = +1`, `false = −1`.

## Proved (no sorry, standard axioms only)
* Spin algebra: `JpJm_apply`, `JmJp_apply`, `J1_herm`, `J2_herm`, `J3_herm`,
  `pair_sum` (`J₁ᴴJ₁ + J₂ᴴJ₂ = diag(j(j+1) − m²)`), `casimir` (`Σ_a J_aᴴJ_a = j(j+1)·1`),
  extremes `pair_eig_ge`, `pair_eig_min`, `pair_eig_le`, `pair_eig_max`.
* `casimir_sh`: the partial Casimir on the shell, `Σ_a (J^τ_a)ᴴ J^τ_a = j_τ(j_τ+1)·1`.
* **Thm V.3 (Parseval frame)** `parseval_killing_frame`: `Σ_τ Σ_a (R^τ_a)ᴴ R^τ_a = 1` for every
  `k ≥ 1`, `σ`, `R > 0`; `casimir_factorization` (`2V_R Σ (T^τ_a)ᴴT^τ_a = κ_k·1`, i.e. `𝒜*𝒜 = A`).
* **Chiral frame (Thm V.4)** `chiral_frame`: `S_τ = ½(1 − 2τσ/(k+2))·1`; `chiral_bounds`
  (`1/6 ≤ S_τ ≤ 5/6`), `chiral_bounds_sharp` (both attained at `k = 1`).
* **Two probes (Lemma V.5, Thm V.6)**: `two_probe_energy` (diagonal form),
  `two_probe_bound` (`2V_R(‖T^τ_1v‖² + ‖T^τ_2v‖²) ≥ ‖v‖²/(3R²)` on every shell `k ≥ 1`),
  `two_probe_sharp` (attained at `k = 1`, `τσ = +1`), `two_probes_determine` (injectivity).
* **Conditioning (Thm V.8)** `pair_condition`: the normalised pair frame operator is diagonal with
  eigenvalues `S_τ (j(j+1) − m²)/(j(j+1))`, `λ_min = S_τ/(j+1) > 0`,
  `λ_max = (…)(j(j+1) − ν)`, both attained, `λ_max/λ_min = j + 1 − ν/j`
  (`ν = 0` integer spin, `1/4` half-integer), i.e. `cond₂ = √(j+1)` resp. `√(j+1−1/(4j))`.

## Not formalised (model boundary)
* The identification of the model with actual divergence-free fields on `S³`: the
  decomposition `E_{k,σ} ≅ V_{j₊}⊗V_{j₋}`, the KB response lemma, and the Killing-basis
  normalisation are the *inputs* of the model, not proved here.
* The two-probe results use the standard orthonormal pair `(K₁, K₂)` of the `τ` factor; for an
  arbitrary orthonormal pair they follow by `SU(2)` rotation covariance, which is not formalised.
* Statements are per shell (the global `L²` statements follow by shell orthogonality).
-/

open Matrix Complex Finset

namespace APEX.Archive.W085

section Spin
variable (N : ℕ)

/-- Spin `j = (N−1)/2` and weights `m_r = r − j`, `r = 0,…,N−1`. -/
noncomputable def jv : ℝ := ((N : ℝ) - 1) / 2
noncomputable def mv (r : Fin N) : ℝ := (r : ℝ) - jv N

/-- Ladder coefficients `A_n = √((N−1−n)(n+1)) = √(j(j+1) − m(m+1))`. -/
noncomputable def A (n : ℕ) : ℝ := Real.sqrt (((N : ℝ) - 1 - n) * (n + 1))

/-- Raising operator `J₊ e_n = A_n e_{n+1}`. -/
noncomputable def Jp : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun r c => if (r : ℕ) = (c : ℕ) + 1 then (A N c : ℂ) else 0

/-- The three Hermitian spin-`j` generators `J₁ = (J₊+J₋)/2`, `J₂ = (J₊−J₋)/(2i)`, `J₃ = diag m`. -/
noncomputable def J1 : Matrix (Fin N) (Fin N) ℂ := (1 / 2 : ℂ) • (Jp N + (Jp N)ᴴ)
noncomputable def J2 : Matrix (Fin N) (Fin N) ℂ := (-I / 2) • (Jp N - (Jp N)ᴴ)
noncomputable def J3 : Matrix (Fin N) (Fin N) ℂ := diagonal fun r => (mv N r : ℂ)

theorem A_sq {n : ℕ} (h : n < N) : A N n ^ 2 = ((N : ℝ) - 1 - n) * (n + 1) := by
  have : (n : ℝ) + 1 ≤ N := by exact_mod_cast h
  exact Real.sq_sqrt (mul_nonneg (by linarith) (by positivity))

theorem JpJm_apply (r c : Fin N) :
    (Jp N * (Jp N)ᴴ) r c = if r = c then (((r : ℝ) * ((N : ℝ) - r) : ℝ) : ℂ) else 0 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Jp, Matrix.of_apply]
  by_cases hrc : r = c
  · subst hrc
    simp only [if_true]
    rcases Nat.eq_zero_or_pos (r : ℕ) with h0 | hpos
    · rw [sum_eq_zero fun l _ => by rw [if_neg (by omega)]; simp]
      have : ((r : ℕ) : ℝ) = 0 := by exact_mod_cast h0
      rw [this]; simp
    · have hl : (r : ℕ) - 1 < N := by omega
      rw [sum_eq_single (⟨(r : ℕ) - 1, hl⟩ : Fin N)]
      · have hc : (r : ℕ) = (r : ℕ) - 1 + 1 := by omega
        simp only [Fin.val_mk]
        rw [if_pos hc]
        rw [Complex.star_def, Complex.conj_ofReal, ← ofReal_mul, ← sq, A_sq N hl]
        congr 1; push_cast [Nat.cast_sub (show 1 ≤ (r : ℕ) by omega)]; ring
      · intro l _ hl'
        have : (r : ℕ) ≠ l + 1 := fun h => hl' (Fin.ext (by simp; omega))
        simp [this]
      · simp
  · rw [if_neg hrc]
    refine sum_eq_zero fun l _ => ?_
    by_cases h1 : (r : ℕ) = l + 1
    · have h2 : ¬ (c : ℕ) = l + 1 := fun h2 => hrc (Fin.ext (by omega))
      simp [h2]
    · simp [h1]

theorem JmJp_apply (r c : Fin N) :
    ((Jp N)ᴴ * Jp N) r c = if r = c then ((((N : ℝ) - 1 - r) * (r + 1) : ℝ) : ℂ) else 0 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Jp, Matrix.of_apply]
  by_cases hrc : r = c
  · subst hrc
    simp only [if_true]
    by_cases hN : (r : ℕ) + 1 < N
    · rw [sum_eq_single (⟨(r : ℕ) + 1, hN⟩ : Fin N)]
      · simp only [if_true]
        rw [Complex.star_def, Complex.conj_ofReal, ← ofReal_mul, ← sq, A_sq N r.isLt]
      · intro l _ hl'
        have : (l : ℕ) ≠ r + 1 := fun h => hl' (Fin.ext (by simp; omega))
        simp [this]
      · simp
    · have hr : (r : ℕ) + 1 = N := by omega
      rw [sum_eq_zero fun l _ => by
        have : (l : ℕ) ≠ r + 1 := by omega
        simp [this]]
      have : ((N : ℝ) - 1 - r) = 0 := by
        have : ((r : ℕ) : ℝ) + 1 = N := by exact_mod_cast hr
        linarith
      simp [this]
  · rw [if_neg hrc]
    refine sum_eq_zero fun l _ => ?_
    by_cases h1 : (l : ℕ) = r + 1
    · have h2 : ¬ (l : ℕ) = c + 1 := fun h2 => hrc (Fin.ext (by omega))
      simp [h2]
    · simp [h1]

theorem J1_herm : (J1 N)ᴴ = J1 N := by
  simp only [J1, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose]
  rw [add_comm]; congr 1; simp

theorem J2_herm : (J2 N)ᴴ = J2 N := by
  simp only [J2, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
  have : star (-I / 2) = -(-I / 2) := by simp [Complex.ext_iff]; norm_num
  rw [this, neg_smul, ← smul_neg, neg_sub]

theorem J3_herm : (J3 N)ᴴ = J3 N := by
  simp [J3, diagonal_conjTranspose]

/-- **Two-axis operator** `J₁ᴴJ₁ + J₂ᴴJ₂ = J₁² + J₂² = j(j+1) − J₃²` (diagonal). -/
theorem pair_sum :
    (J1 N)ᴴ * J1 N + (J2 N)ᴴ * J2 N =
      diagonal fun r => ((jv N * (jv N + 1) - mv N r ^ 2 : ℝ) : ℂ) := by
  rw [J1_herm, J2_herm]
  have e : J1 N * J1 N + J2 N * J2 N = (1 / 2 : ℂ) • (Jp N * (Jp N)ᴴ + (Jp N)ᴴ * Jp N) := by
    simp only [J1, J2, smul_mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub]
    have hI : (-I / 2) * (-I / 2) = (-1 / 4 : ℂ) := by
      ring_nf; rw [I_sq]; ring
    rw [hI]
    module
  rw [e]
  ext r c
  simp only [Matrix.smul_apply, Matrix.add_apply, JpJm_apply, JmJp_apply, diagonal_apply, smul_eq_mul]
  by_cases h : r = c
  · subst h; simp only [if_true]
    simp only [jv, mv]; push_cast; ring
  · simp [h]

/-- **Casimir** `J₁ᴴJ₁ + J₂ᴴJ₂ + J₃ᴴJ₃ = j(j+1) · 1`. -/
theorem casimir :
    (J1 N)ᴴ * J1 N + (J2 N)ᴴ * J2 N + (J3 N)ᴴ * J3 N = ((jv N * (jv N + 1) : ℝ) : ℂ) • 1 := by
  rw [pair_sum, J3_herm, J3, diagonal_mul_diagonal]
  ext r c
  simp only [Matrix.add_apply, diagonal_apply, Matrix.smul_apply, one_apply, smul_eq_mul]
  by_cases h : r = c
  · subst h; simp only [if_true, Matrix.one_apply_eq]; push_cast; ring
  · simp [h]

end Spin

section SpinExtremes
variable (N : ℕ)

theorem mv_sq_le (r : Fin N) : mv N r ^ 2 ≤ jv N ^ 2 := by
  have h1 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have h2 : (r : ℝ) + 1 ≤ N := by exact_mod_cast r.isLt
  simp only [mv, jv]
  nlinarith

/-- Two-axis eigenvalues `e_m = j(j+1) − m²` are `≥ j`, with equality at `m = −j`. -/
theorem pair_eig_ge (r : Fin N) : jv N ≤ jv N * (jv N + 1) - mv N r ^ 2 := by
  have := mv_sq_le N r; nlinarith

theorem pair_eig_min (hN : 0 < N) :
    jv N * (jv N + 1) - mv N ⟨0, hN⟩ ^ 2 = jv N := by
  simp only [mv, jv, Fin.val_mk, Nat.cast_zero]; ring

/-- `ν = 0` for integer spin (`N` odd), `ν = 1/4` for half-integer spin (`N` even). -/
noncomputable def nu : ℝ := if Even N then 1 / 4 else 0

theorem pair_eig_le (r : Fin N) : jv N * (jv N + 1) - mv N r ^ 2 ≤ jv N * (jv N + 1) - nu N := by
  have : nu N ≤ mv N r ^ 2 := by
    unfold nu
    split_ifs with hE
    · obtain ⟨q, hq⟩ := hE
      have hz : ((2 * (r : ℤ) - 2 * q + 1) : ℤ) ^ 2 ≥ 1 := by
        have : (2 * (r : ℤ) - 2 * q + 1) ≠ 0 := by omega
        nlinarith [sq_nonneg (2 * (r : ℤ) - 2 * q + 1), Int.one_le_abs this, sq_abs (2 * (r : ℤ) - 2 * q + 1)]
      have hz' : ((2 * (r : ℝ) - 2 * q + 1)) ^ 2 ≥ 1 := by exact_mod_cast hz
      have hN : (N : ℝ) = q + q := by exact_mod_cast hq
      simp only [mv, jv, hN]
      nlinarith
    · exact sq_nonneg _
  linarith

theorem pair_eig_max (hN : 0 < N) :
    ∃ r : Fin N, jv N * (jv N + 1) - mv N r ^ 2 = jv N * (jv N + 1) - nu N := by
  unfold nu
  split_ifs with hE
  · obtain ⟨q, hq⟩ := hE
    refine ⟨⟨q, by omega⟩, ?_⟩
    have hN' : (N : ℝ) = q + q := by exact_mod_cast hq
    simp only [mv, jv, Fin.val_mk, hN']; ring
  · obtain ⟨q, hq⟩ := Nat.not_even_iff_odd.mp hE
    refine ⟨⟨q, by omega⟩, ?_⟩
    have hN' : (N : ℝ) = 2 * q + 1 := by exact_mod_cast hq
    simp only [mv, jv, Fin.val_mk, hN']; ring

end SpinExtremes

section Shell
open scoped Kronecker

/-- Signs: `true = +1`, `false = −1`. -/
def sg (b : Bool) : ℝ := if b then 1 else -1

/-- `2j_τ + 1 = k + 2 + τσ` on the signed shell `E_{k,σ}` (`τσ = +1` iff `τ = σ`). -/
def Nt (k : ℕ) (σ τ : Bool) : ℕ := if τ = σ then k + 3 else k + 1

/-- Index set of the shell model `E_{k,σ} ≅ V_{j₊} ⊗ V_{j₋}`, `dim = (k+1)(k+3)`. -/
abbrev Idx (k : ℕ) (σ : Bool) := Fin (Nt k σ true) × Fin (Nt k σ false)

theorem card_Idx (k : ℕ) (σ : Bool) : Fintype.card (Idx k σ) = (k + 1) * (k + 3) := by
  cases σ <;> simp [Nt, Fintype.card_prod] <;> ring

noncomputable def Jg (N : ℕ) (a : Fin 3) : Matrix (Fin N) (Fin N) ℂ := ![J1 N, J2 N, J3 N] a

theorem casimir_g (N : ℕ) : ∑ a, (Jg N a)ᴴ * Jg N a = ((jv N * (jv N + 1) : ℝ) : ℂ) • 1 := by
  rw [Fin.sum_univ_three]; exact casimir N

/-- The `su(2)_τ` generators on the shell (`τ = true`: left factor). -/
noncomputable def Jsh (k : ℕ) (σ : Bool) : Bool → Fin 3 → Matrix (Idx k σ) (Idx k σ) ℂ
  | true, a => Jg (Nt k σ true) a ⊗ₖ 1
  | false, a => 1 ⊗ₖ Jg (Nt k σ false) a

/-- Spin of the `τ` factor, `j_τ = (k+1+τσ)/2`. -/
noncomputable def jt (k : ℕ) (σ τ : Bool) : ℝ := jv (Nt k σ τ)

theorem casimir_sh (k : ℕ) (σ τ : Bool) :
    ∑ a, (Jsh k σ τ a)ᴴ * Jsh k σ τ a = ((jt k σ τ * (jt k σ τ + 1) : ℝ) : ℂ) • 1 := by
  cases τ
  · have h := casimir_g (Nt k σ false)
    rw [Fin.sum_univ_three] at h
    rw [Fin.sum_univ_three]
    simp only [Jsh, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, one_mul]
    rw [← kronecker_add, ← kronecker_add, h, kronecker_smul, one_kronecker_one]
    rfl
  · have h := casimir_g (Nt k σ true)
    rw [Fin.sum_univ_three] at h
    rw [Fin.sum_univ_three]
    simp only [Jsh, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, one_mul]
    rw [← add_kronecker, ← add_kronecker, h, smul_kronecker, one_kronecker_one]
    rfl

end Shell

section Frame
open scoped Kronecker
variable (k : ℕ) (σ : Bool) (Rr : ℝ)

/-- `V_R = 2π²R³`, Stokes eigenvalue `κ_k = k(k+4)/R²`. -/
noncomputable def VR : ℝ := 2 * Real.pi ^ 2 * Rr ^ 3
noncomputable def kap : ℝ := k * (k + 4) / Rr ^ 2
/-- `τσ ∈ {±1}`. -/
def ts (τ : Bool) : ℝ := if τ = σ then 1 else -1
/-- Killing–Beltrami response scalar: `T^τ_a = Q(K^τ_a,·) = θ_τ · i J^τ_a` with
`θ_τ = (1 − 2τσ/(k+2)) / (R √V_R)` (KB lemma `2Q(K,v) = (1 − 2τσ/(k+2))[K,v]` and
`L_{K^τ_a} = (2/(R√V_R)) i J^τ_a`). -/
noncomputable def θ (τ : Bool) : ℝ := (1 - 2 * ts σ τ / (k + 2)) / (Rr * Real.sqrt (VR Rr))
noncomputable def T (τ : Bool) (a : Fin 3) : Matrix (Idx k σ) (Idx k σ) ℂ :=
  ((θ k σ Rr τ : ℂ) * I) • Jsh k σ τ a
/-- Normalized responses `R^τ_a = √(2V_R) T^τ_a A^{−1/2}` (`A = κ_k` on the shell). -/
noncomputable def Rop (τ : Bool) (a : Fin 3) : Matrix (Idx k σ) (Idx k σ) ℂ :=
  ((Real.sqrt (2 * VR Rr / kap k Rr) : ℝ) : ℂ) • T k σ Rr τ a

variable {k σ Rr}

theorem VR_pos (hR : 0 < Rr) : 0 < VR Rr := by unfold VR; positivity
theorem kap_pos (hk : 1 ≤ k) (hR : 0 < Rr) : 0 < kap k Rr := by
  unfold kap; have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  positivity

theorem star_ofReal_mul_I (x : ℝ) : star ((x : ℂ) * I) * ((x : ℂ) * I) = ((x ^ 2 : ℝ) : ℂ) := by
  simp only [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring_nf; rw [I_sq]; ring

theorem TT (τ : Bool) (a : Fin 3) :
    (T k σ Rr τ a)ᴴ * T k σ Rr τ a = ((θ k σ Rr τ ^ 2 : ℝ) : ℂ) • ((Jsh k σ τ a)ᴴ * Jsh k σ τ a) := by
  rw [T, conjTranspose_smul, smul_mul_smul_comm, star_ofReal_mul_I]

theorem RR (hk : 1 ≤ k) (hR : 0 < Rr) (τ : Bool) (a : Fin 3) :
    (Rop k σ Rr τ a)ᴴ * Rop k σ Rr τ a
      = ((2 * VR Rr / kap k Rr * θ k σ Rr τ ^ 2 : ℝ) : ℂ) • ((Jsh k σ τ a)ᴴ * Jsh k σ τ a) := by
  rw [Rop, conjTranspose_smul, smul_mul_smul_comm, TT, smul_smul]
  congr 1
  have h := Real.sq_sqrt (div_pos (mul_pos two_pos (VR_pos hR)) (kap_pos hk hR)).le
  simp only [Complex.star_def, Complex.conj_ofReal]
  rw [← ofReal_mul, ← ofReal_mul, ← sq, h]

theorem jt_val (τ : Bool) : jt k σ τ = ((k : ℝ) + 1 + ts σ τ) / 2 := by
  unfold jt jv Nt ts; split_ifs <;> push_cast <;> ring

theorem theta_sq (hR : 0 < Rr) (τ : Bool) :
    θ k σ Rr τ ^ 2 = (1 - 2 * ts σ τ / (k + 2)) ^ 2 / (Rr ^ 2 * VR Rr) := by
  rw [θ, div_pow, mul_pow, Real.sq_sqrt (VR_pos hR).le]

theorem ts_cases (τ : Bool) : ts σ τ = 1 ∨ ts σ τ = -1 := by
  unfold ts; split_ifs <;> simp

/-- Scalar of the chiral frame operator: `(2V_R/κ_k) θ_τ² j_τ(j_τ+1) = (1 − 2τσ/(k+2))/2`. -/
theorem chiral_scalar (hk : 1 ≤ k) (hR : 0 < Rr) (τ : Bool) :
    2 * VR Rr / kap k Rr * θ k σ Rr τ ^ 2 * (jt k σ τ * (jt k σ τ + 1))
      = 1 / 2 * (1 - 2 * ts σ τ / (k + 2)) := by
  have hV := (VR_pos hR).ne'
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [theta_sq hR, jt_val, kap]
  rcases ts_cases (σ := σ) τ with h | h <;> rw [h] <;> field_simp <;> ring

/-- **Exact chiral frame operator** `S_τ = Σ_a (R^τ_a)ᴴ R^τ_a = ½(1 − 2τσ/(k+2)) · I`. -/
theorem chiral_frame (hk : 1 ≤ k) (hR : 0 < Rr) (τ : Bool) :
    ∑ a, (Rop k σ Rr τ a)ᴴ * Rop k σ Rr τ a = ((1 / 2 * (1 - 2 * ts σ τ / (k + 2)) : ℝ) : ℂ) • 1 := by
  simp only [RR hk hR]
  rw [← Finset.smul_sum, casimir_sh, smul_smul, ← ofReal_mul, chiral_scalar hk hR]

/-- Sharp bounds `1/6 ≤ S_τ ≤ 5/6` (both attained at `k = 1`). -/
theorem chiral_bounds (hk : 1 ≤ k) (τ : Bool) :
    1 / 6 ≤ 1 / 2 * (1 - 2 * ts σ τ / (k + 2)) ∧ 1 / 2 * (1 - 2 * ts σ τ / (k + 2)) ≤ 5 / 6 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0 : ℝ) < k + 2 := by linarith
  rcases ts_cases (σ := σ) τ with h | h <;> rw [h] <;> constructor <;>
    rw [← sub_nonneg] <;> field_simp <;> nlinarith

theorem chiral_bounds_sharp :
    (1 / 2 * (1 - 2 * (1 : ℝ) / ((1 : ℕ) + 2)) = 1 / 6) ∧
      (1 / 2 * (1 - 2 * (-1 : ℝ) / ((1 : ℕ) + 2)) = 5 / 6) := by
  constructor <;> norm_num

/-- **Thm V.3 (Parseval Killing-response frame, EXACT in the shell model)**:
`Σ_{τ=±} Σ_{a=1}^3 (R^τ_a)ᴴ R^τ_a = I` on every signed shell `E_{k,σ}`, `k ≥ 1`. -/
theorem parseval_killing_frame (hk : 1 ≤ k) (hR : 0 < Rr) :
    ∑ τ : Bool, ∑ a, (Rop k σ Rr τ a)ᴴ * Rop k σ Rr τ a = 1 := by
  rw [Fintype.sum_bool, chiral_frame hk hR, chiral_frame hk hR, ← add_smul, ← ofReal_add]
  have : 1 / 2 * (1 - 2 * ts σ true / (k + 2)) + 1 / 2 * (1 - 2 * ts σ false / (k + 2)) = (1 : ℝ) := by
    have hp : (0 : ℝ) < k + 2 := by positivity
    unfold ts; cases σ <;> simp <;> field_simp <;> ring
  rw [this]; simp

/-- **Casimir factorization** `𝒜*𝒜 = A`: `2V_R Σ_{τ,a} (T^τ_a)ᴴ T^τ_a = κ_k · I`. -/
theorem casimir_factorization (hk : 1 ≤ k) (hR : 0 < Rr) :
    ((2 * VR Rr : ℝ) : ℂ) • ∑ τ : Bool, ∑ a, (T k σ Rr τ a)ᴴ * T k σ Rr τ a
      = ((kap k Rr : ℝ) : ℂ) • 1 := by
  have h := parseval_killing_frame (σ := σ) hk hR
  have hκ := (kap_pos hk hR).ne'
  have e : ∀ τ a, (Rop k σ Rr τ a)ᴴ * Rop k σ Rr τ a
      = ((2 * VR Rr / kap k Rr : ℝ) : ℂ) • ((T k σ Rr τ a)ᴴ * T k σ Rr τ a) := by
    intro τ a
    rw [RR hk hR, TT, smul_smul, ← ofReal_mul]
  simp only [e, ← Finset.smul_sum] at h
  have := congrArg (fun X => ((kap k Rr : ℝ) : ℂ) • X) h
  simp only [smul_smul, ← ofReal_mul] at this
  rw [show kap k Rr * (2 * VR Rr / kap k Rr) = 2 * VR Rr by field_simp] at this
  exact this

end Frame

section TwoProbe
open scoped Kronecker
variable {k : ℕ} {σ : Bool} {Rr : ℝ}

/-- Diagonal of the two-axis operator `J₁² + J₂² = j(j+1) − J₃²` of the `τ` factor. -/
noncomputable def pairDiag (k : ℕ) (σ τ : Bool) (p : Idx k σ) : ℝ :=
  match τ with
  | true => jv (Nt k σ true) * (jv (Nt k σ true) + 1) - mv (Nt k σ true) p.1 ^ 2
  | false => jv (Nt k σ false) * (jv (Nt k σ false) + 1) - mv (Nt k σ false) p.2 ^ 2

theorem pair_sh (τ : Bool) :
    (Jsh k σ τ 0)ᴴ * Jsh k σ τ 0 + (Jsh k σ τ 1)ᴴ * Jsh k σ τ 1
      = diagonal fun p => ((pairDiag k σ τ p : ℝ) : ℂ) := by
  cases τ
  · have h := pair_sum (Nt k σ false)
    simp only [Jsh, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, one_mul]
    rw [← kronecker_add]
    change 1 ⊗ₖ ((J1 _)ᴴ * J1 _ + (J2 _)ᴴ * J2 _) = _
    rw [h]
    ext ⟨r, l⟩ ⟨r', l'⟩
    simp only [kronecker_apply, diagonal_apply, one_apply, pairDiag, Prod.mk.injEq]
    by_cases h1 : r = r' <;> by_cases h2 : l = l' <;> simp [h1, h2, Matrix.one_apply]
  · have h := pair_sum (Nt k σ true)
    simp only [Jsh, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, one_mul]
    rw [← add_kronecker]
    change ((J1 _)ᴴ * J1 _ + (J2 _)ᴴ * J2 _) ⊗ₖ 1 = _
    rw [h]
    ext ⟨r, l⟩ ⟨r', l'⟩
    simp only [kronecker_apply, diagonal_apply, one_apply, pairDiag, Prod.mk.injEq]
    by_cases h1 : r = r' <;> by_cases h2 : l = l' <;> simp [h1, h2, Matrix.one_apply]

theorem pairDiag_ge (τ : Bool) (p : Idx k σ) : jt k σ τ ≤ pairDiag k σ τ p := by
  cases τ
  · exact pair_eig_ge _ p.2
  · exact pair_eig_ge _ p.1

/-- Squared `L²` norm `‖v‖² = Σ |v_p|²`. -/
noncomputable def nsq {ι : Type*} [Fintype ι] (v : ι → ℂ) : ℝ := ∑ p, Complex.normSq (v p)

theorem nsq_mulVec {ι : Type*} [Fintype ι] (X : Matrix ι ι ℂ) (v : ι → ℂ) :
    nsq (X *ᵥ v) = (star v ⬝ᵥ ((Xᴴ * X) *ᵥ v)).re := by
  rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec]
  simp only [nsq, dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [Complex.star_def, Complex.mul_re, Complex.normSq_apply]

theorem quad_diag {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) (v : ι → ℂ) :
    (star v ⬝ᵥ (diagonal (fun p => (d p : ℂ)) *ᵥ v)).re = ∑ p, d p * Complex.normSq (v p) := by
  simp only [dotProduct, mulVec_diagonal, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
  ring

/-- Raw two-probe energy is the diagonal quadratic form `Σ_p θ_τ² e_p |v_p|²`. -/
theorem two_probe_energy (τ : Bool) (v : Idx k σ → ℂ) :
    nsq (T k σ Rr τ 0 *ᵥ v) + nsq (T k σ Rr τ 1 *ᵥ v)
      = ∑ p, θ k σ Rr τ ^ 2 * pairDiag k σ τ p * Complex.normSq (v p) := by
  have hd : ((θ k σ Rr τ ^ 2 : ℝ) : ℂ) • diagonal (fun p => ((pairDiag k σ τ p : ℝ) : ℂ))
      = diagonal (fun p => ((θ k σ Rr τ ^ 2 * pairDiag k σ τ p : ℝ) : ℂ)) := by
    ext p q; by_cases h : p = q <;> simp [diagonal_apply, h]
  rw [nsq_mulVec, nsq_mulVec, ← Complex.add_re, ← dotProduct_add, ← add_mulVec, TT, TT,
    ← smul_add, pair_sh, hd, quad_diag]

end TwoProbe

section TwoProbeBounds
open scoped Kronecker
variable {k : ℕ} {σ : Bool} {Rr : ℝ}

theorem two_probe_scalar (hk : 1 ≤ k) (hR : 0 < Rr) (τ : Bool) :
    1 / (3 * Rr ^ 2) ≤ 2 * VR Rr * θ k σ Rr τ ^ 2 * jt k σ τ := by
  have hV := (VR_pos hR).ne'
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hR2 : 0 < Rr ^ 2 := by positivity
  rw [theta_sq hR, jt_val]
  have e : 2 * VR Rr * ((1 - 2 * ts σ τ / (k + 2)) ^ 2 / (Rr ^ 2 * VR Rr)) * ((k + 1 + ts σ τ) / 2)
      = (1 - 2 * ts σ τ / (k + 2)) ^ 2 * (k + 1 + ts σ τ) / Rr ^ 2 := by field_simp
  rw [e, div_le_div_iff₀ (by positivity) hR2]
  rcases ts_cases (σ := σ) τ with h | h <;> rw [h]
  · have h3 : (1 - 2 * 1 / ((k : ℝ) + 2)) ^ 2 * (k + 1 + 1) = k ^ 2 / (k + 2) := by
      field_simp; ring
    have hX : 1 / 3 ≤ (k : ℝ) ^ 2 / (k + 2) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
    rw [h3]; nlinarith
  · have h3 : (1 - 2 * (-1) / ((k : ℝ) + 2)) = (k + 4) / (k + 2) := by field_simp; ring
    rw [h3]
    have h1 : (1 : ℝ) ≤ ((k + 4) / (k + 2)) ^ 2 := by
      rw [div_pow, le_div_iff₀ (by positivity)]; nlinarith
    have hX : 1 / 3 ≤ ((k + 4) / ((k : ℝ) + 2)) ^ 2 * (k + 1 + -1) := by nlinarith
    nlinarith

/-- **Sharp global two-probe bound** (Thm V.6): for either chirality, every shell `k ≥ 1`,
`2V_R (‖T^τ_1 v‖² + ‖T^τ_2 v‖²) ≥ ‖v‖²/(3R²)`. -/
theorem two_probe_bound (hk : 1 ≤ k) (hR : 0 < Rr) (τ : Bool) (v : Idx k σ → ℂ) :
    1 / (3 * Rr ^ 2) * nsq v ≤ 2 * VR Rr * (nsq (T k σ Rr τ 0 *ᵥ v) + nsq (T k σ Rr τ 1 *ᵥ v)) := by
  rw [two_probe_energy, nsq, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ => ?_
  have h1 := two_probe_scalar (σ := σ) hk hR τ
  have h2 := pairDiag_ge (k := k) (σ := σ) τ p
  have hθ : 0 ≤ 2 * VR Rr * θ k σ Rr τ ^ 2 := by have := VR_pos hR; positivity
  have hn := Complex.normSq_nonneg (v p)
  have : 1 / (3 * Rr ^ 2) ≤ 2 * VR Rr * θ k σ Rr τ ^ 2 * pairDiag k σ τ p :=
    h1.trans (mul_le_mul_of_nonneg_left h2 hθ)
  nlinarith

/-- **Two orthonormal same-chirality probes determine the field**: if both responses vanish,
`v = 0`. -/
theorem two_probes_determine (hk : 1 ≤ k) (hR : 0 < Rr) (τ : Bool) (v : Idx k σ → ℂ)
    (h0 : T k σ Rr τ 0 *ᵥ v = 0) (h1 : T k σ Rr τ 1 *ᵥ v = 0) : v = 0 := by
  have hb := two_probe_bound (σ := σ) hk hR τ v
  rw [h0, h1] at hb
  simp only [nsq, Pi.zero_apply, map_zero, Finset.sum_const_zero, add_zero, mul_zero] at hb
  have hpos : 0 < 1 / (3 * Rr ^ 2) := by positivity
  have hle : nsq v ≤ 0 := by unfold nsq; nlinarith
  funext p
  have hsum : ∑ q, Complex.normSq (v q) = 0 :=
    le_antisymm hle (Finset.sum_nonneg fun q _ => Complex.normSq_nonneg _)
  have := (Finset.sum_eq_zero_iff_of_nonneg fun q _ => Complex.normSq_nonneg (v q)).mp hsum p
    (Finset.mem_univ p)
  simpa using this

theorem Nt_pos (τ : Bool) : 0 < Nt k σ τ := by unfold Nt; split_ifs <;> omega

/-- The constant `1/(3R²)` is attained (shell `k = 1`, `τσ = +1`, lowest weight). -/
theorem two_probe_sharp (hR : 0 < Rr) (σ : Bool) :
    ∃ v : Idx 1 σ → ℂ, v ≠ 0 ∧
      2 * VR Rr * (nsq (T 1 σ Rr σ 0 *ᵥ v) + nsq (T 1 σ Rr σ 1 *ᵥ v)) = 1 / (3 * Rr ^ 2) * nsq v := by
  set p0 : Idx 1 σ := (⟨0, Nt_pos true⟩, ⟨0, Nt_pos false⟩)
  refine ⟨Pi.single p0 1, fun h => by simpa using congrFun h p0, ?_⟩
  rw [two_probe_energy]
  have hsum : ∀ (f : Idx 1 σ → ℝ), ∑ p, f p * Complex.normSq ((Pi.single p0 (1 : ℂ) : Idx 1 σ → ℂ) p)
      = f p0 := by
    intro f
    rw [Finset.sum_eq_single p0 (fun q _ hq => by simp [Pi.single_apply, hq]) (by simp)]
    simp
  have hn : nsq (Pi.single p0 (1 : ℂ) : Idx 1 σ → ℂ) = 1 := by
    have := hsum (fun _ => 1); simpa [nsq] using this
  rw [hsum (fun p => θ 1 σ Rr σ ^ 2 * pairDiag 1 σ σ p), hn]
  have hd : pairDiag 1 σ σ p0 = jt 1 σ σ := by
    cases σ
    · exact pair_eig_min _ (Nt_pos false)
    · exact pair_eig_min _ (Nt_pos true)
  rw [hd, theta_sq hR, jt_val]
  have hts : ts σ σ = 1 := by simp [ts]
  rw [hts]
  have hV := (VR_pos hR).ne'
  field_simp
  norm_num

/-- **Exact pair spectrum and condition number** (Lemma V.5 / Thm V.8, shell model): the
normalized two-probe frame operator is diagonal with eigenvalues
`λ_p = (2V_R/κ_k) θ_τ² (j(j+1) − m_p²) = S_τ (j(j+1) − m²)/(j(j+1))`; its minimum
`λ_min = (2V_R/κ_k)θ_τ² j = S_τ/(j+1) > 0` and maximum `λ_max = (2V_R/κ_k)θ_τ² (j(j+1) − ν)`
(`ν = 0` for integer `j`, `1/4` for half-integer `j`) are attained, and
`λ_max/λ_min = j + 1 − ν/j`, i.e. `cond₂ = √(j+1)` resp. `√(j+1−1/(4j))`. -/
theorem pair_condition (hk : 1 ≤ k) (hR : 0 < Rr) (τ : Bool) :
    let c := 2 * VR Rr / kap k Rr * θ k σ Rr τ ^ 2
    let j := jt k σ τ
    let ν := nu (Nt k σ τ)
    (∑ a ∈ ({0, 1} : Finset (Fin 3)), (Rop k σ Rr τ a)ᴴ * Rop k σ Rr τ a
        = diagonal fun p => ((c * pairDiag k σ τ p : ℝ) : ℂ)) ∧
    (∀ p, c * j ≤ c * pairDiag k σ τ p) ∧ (∃ p, c * pairDiag k σ τ p = c * j) ∧
    (∀ p, c * pairDiag k σ τ p ≤ c * (j * (j + 1) - ν)) ∧
    (∃ p, c * pairDiag k σ τ p = c * (j * (j + 1) - ν)) ∧
    c * j = (1 / 2 * (1 - 2 * ts σ τ / (k + 2))) / (j + 1) ∧
    0 < c * j ∧
    c * (j * (j + 1) - ν) / (c * j) = j + 1 - ν / j := by
  intro c j ν
  have hj : 0 < j := by
    simp only [j, jt_val]; have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rcases ts_cases (σ := σ) τ with h | h <;> rw [h] <;> linarith
  have hc : 0 < c := by
    have hS := chiral_scalar (σ := σ) hk hR τ
    have hb := (chiral_bounds (σ := σ) hk τ).1
    have hjj : 0 < j * (j + 1) := by positivity
    have : 0 < c * (j * (j + 1)) := by simp only [c, j] at hjj ⊢; rw [hS]; linarith
    exact pos_of_mul_pos_left this hjj.le
  have hdiag : ∀ p, ∃ r, pairDiag k σ τ p = jv (Nt k σ τ) * (jv (Nt k σ τ) + 1) - mv (Nt k σ τ) r ^ 2 := by
    intro p; cases τ
    · exact ⟨p.2, rfl⟩
    · exact ⟨p.1, rfl⟩
  have hex : ∀ r : Fin (Nt k σ τ), ∃ p : Idx k σ,
      pairDiag k σ τ p = jv (Nt k σ τ) * (jv (Nt k σ τ) + 1) - mv (Nt k σ τ) r ^ 2 := by
    intro r; cases τ
    · exact ⟨(⟨0, Nt_pos true⟩, r), rfl⟩
    · exact ⟨(r, ⟨0, Nt_pos false⟩), rfl⟩
  refine ⟨?_, fun p => ?_, ?_, fun p => ?_, ?_, ?_, mul_pos hc hj, ?_⟩
  · rw [Finset.sum_pair (by decide), RR hk hR, RR hk hR, ← smul_add, pair_sh]
    ext p q; by_cases h : p = q <;> simp [diagonal_apply, h, c]
  · obtain ⟨r, hr⟩ := hdiag p
    rw [hr]; exact mul_le_mul_of_nonneg_left (pair_eig_ge _ r) hc.le
  · obtain ⟨p, hp⟩ := hex ⟨0, Nt_pos τ⟩
    exact ⟨p, by rw [hp, pair_eig_min]; rfl⟩
  · obtain ⟨r, hr⟩ := hdiag p
    rw [hr]; exact mul_le_mul_of_nonneg_left (pair_eig_le _ r) hc.le
  · obtain ⟨r, hr⟩ := pair_eig_max (Nt k σ τ) (Nt_pos τ)
    obtain ⟨p, hp⟩ := hex r
    exact ⟨p, by rw [hp, hr]; rfl⟩
  · have hS := chiral_scalar (σ := σ) hk hR τ
    rw [eq_div_iff (by linarith)]
    simp only [c, j] at hS ⊢
    rw [← hS]; ring
  · field_simp

end TwoProbeBounds

end APEX.Archive.W085

