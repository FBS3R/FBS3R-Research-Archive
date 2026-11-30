import APEX.Archive.W081
import Mathlib.Analysis.Matrix.PosDef

/-!
# FBS3R-W081#0, #1 — `CLOSURE_PLAN` forms (*Pregeometric Relational Dynamics …*)

Complements `APEX.Archive.W081` (`speed_ratio_indep`, `common_cone_iff`).
## Proved
* `speed_ratio_target` (#0, verbatim target): `(α₁ν)/(α₂ν) = α₁/α₂` and `α₁ ≠ α₂ → α₁ν ≠ α₂ν`.
* `no_network_equalizes` (#0, "changing `W` cannot equalize speeds"): for fixed distinct
  `α₁, α₂ > 0` there is no operator `L` at all and no eigenmode `ν ≠ 0` on which the standing
  waves of both fields `φ'' + α_a L φ = 0` have the same frequency.
* `det_cone_eq`: `det(−ω² I + t D) = ∏_j (t λ_j − ω²)` for symmetric `D`.
* `common_cone_iff_eig` (#1, target form, `r ≥ 1`): for `D` positive definite,
  `(∀ t>0, ∀ ω, det(−ω²I + tD) = 0 ↔ ∀ j, ω² = t λ_j(D)) ↔ ∃ v² > 0, D = v² I`.
* `common_cone_target_false_r0`: the target with `r = 0` allowed is false (kernel-checked).
-/

namespace APEX.Archive.W081b

open Matrix APEX.Archive.W081

variable {n : Type*} [Fintype n]

/-- `CLOSURE_PLAN` form of Prop. 3 (`ω_a² = α_a ν` on an eigenmode with `ν ≠ 0`). -/
theorem speed_ratio_target (L : Matrix n n ℝ) (z : n → ℝ) (ν α₁ α₂ : ℝ) (_hz : L *ᵥ z = ν • z)
    (hν : ν ≠ 0) (_ha : 0 < α₁ ∧ 0 < α₂) :
    (α₁ * ν) / (α₂ * ν) = α₁ / α₂ ∧ (α₁ ≠ α₂ → α₁ * ν ≠ α₂ * ν) := by
  refine ⟨mul_div_mul_right _ _ hν, fun h e => h (mul_right_cancel₀ hν e)⟩

/-- **Prop. 3, "changing `W` cannot equalize speeds"**: for distinct fixed `α₁ ≠ α₂ > 0` there is
**no** network operator `L` whatsoever and no nonzero eigenmode (`ν ≠ 0`) on which both fields
oscillate at the same frequency. -/
theorem no_network_equalizes (α₁ α₂ : ℝ) (h₁ : 0 < α₁) (h₂ : 0 < α₂) (hne : α₁ ≠ α₂) :
    ¬ ∃ (L : Matrix n n ℝ) (z : n → ℝ) (ν ω : ℝ), z ≠ 0 ∧ L *ᵥ z = ν • z ∧ ν ≠ 0 ∧
      (∀ t : ℝ, -(ω ^ 2) • (Real.cos (ω * t) • z) + α₁ • (L *ᵥ (Real.cos (ω * t) • z)) = 0) ∧
      (∀ t : ℝ, -(ω ^ 2) • (Real.cos (ω * t) • z) + α₂ • (L *ᵥ (Real.cos (ω * t) • z)) = 0) := by
  rintro ⟨L, z, ν, ω, hz, hLz, hν, s₁, s₂⟩
  exact (speed_ratio_indep L z hz ν α₁ α₂ ω ω hLz hν h₁ h₂ s₁ s₂).2 hne rfl

theorem det_sub_eq_prod {r : ℕ} (D : Matrix (Fin r) (Fin r) ℝ) (hH : D.IsHermitian) (s : ℝ) :
    (s • (1 : Matrix (Fin r) (Fin r) ℝ) - D).det = ∏ i, (s - hH.eigenvalues i) := by
  have := congrArg (fun p => Polynomial.eval s p) hH.charpoly_eq
  simp only [Matrix.eval_charpoly, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C] at this
  have e : (s • (1 : Matrix (Fin r) (Fin r) ℝ)) = Matrix.scalar (Fin r) s := by
    ext i j; simp [Matrix.scalar_apply, Matrix.one_apply, Matrix.diagonal_apply]
  rw [e, this]; rfl

theorem det_cone_eq {r : ℕ} (D : Matrix (Fin r) (Fin r) ℝ) (hH : D.IsHermitian) (t ω : ℝ) :
    (-(ω ^ 2) • (1 : Matrix (Fin r) (Fin r) ℝ) + t • D).det
      = ∏ i, (t * hH.eigenvalues i - ω ^ 2) := by
  -- `-(ω²) I + t D = U diag(t λ_i - ω²) U*`
  have h := hH.spectral_theorem
  set U := (hH.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ)
  have hU : U * star U = 1 := Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2
  have hU' : star U * U = 1 := Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2
  have e : -(ω ^ 2) • (1 : Matrix (Fin r) (Fin r) ℝ) + t • D
      = U * Matrix.diagonal (fun i => t * hH.eigenvalues i - ω ^ 2) * star U := by
    conv_lhs => rw [h]
    have hd : Matrix.diagonal (fun i => t * hH.eigenvalues i - ω ^ 2)
        = t • Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) - (ω ^ 2) • (1 : Matrix (Fin r) (Fin r) ℝ) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hd, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, hU]
    simp only [Unitary.conjStarAlgAut_apply, U]
    rw [neg_smul, sub_eq_add_neg, add_comm]
  rw [e, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_comm, ← mul_assoc,
    ← Matrix.det_mul, hU', Matrix.det_one, one_mul]

/-- **Exact claim `FBS3R-W081#1`, `CLOSURE_PLAN` form** (`r ≥ 1`): the characteristic set
`det(−ω² I + t D) = 0` is, for every `t > 0`, exactly the single cone on which
`ω² = t·λ_j(D)` for **all** branches `j`, iff `D = v² I` with `v² > 0`. -/
theorem common_cone_iff_eig {r : ℕ} (hr : 0 < r) (D : Matrix (Fin r) (Fin r) ℝ) (hD : D.PosDef) :
    (∀ t > (0 : ℝ), ∀ ω : ℝ, (-(ω ^ 2) • (1 : Matrix (Fin r) (Fin r) ℝ) + t • D).det = 0 ↔
        ∀ j, ω ^ 2 = t * hD.1.eigenvalues j) ↔
      ∃ v2 : ℝ, 0 < v2 ∧ D = v2 • (1 : Matrix (Fin r) (Fin r) ℝ) := by
  have hH : D.IsHermitian := hD.1
  constructor
  · intro h
    set c := hH.eigenvalues ⟨0, hr⟩
    have hev : ∀ i, hH.eigenvalues i = c := by
      intro i
      have hpos : 0 ≤ hH.eigenvalues i := (Matrix.PosDef.eigenvalues_pos hD i).le
      have h0 : (-(Real.sqrt (hH.eigenvalues i) ^ 2) • (1 : Matrix (Fin r) (Fin r) ℝ) + (1 : ℝ) • D).det = 0 := by
        rw [det_cone_eq D hH]
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [Real.sq_sqrt hpos]; ring)
      have := (h 1 one_pos _).1 h0
      rw [Real.sq_sqrt hpos] at this
      have a := this i; have b := this ⟨0, hr⟩
      simp only [one_mul] at a b
      exact b
    refine ⟨c, Matrix.PosDef.eigenvalues_pos hD _, ?_⟩
    have hdiag : (Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) : Matrix (Fin r) (Fin r) ℝ)
        = algebraMap ℝ _ c := by
      ext i j
      simp [Matrix.diagonal_apply, hev, Matrix.algebraMap_matrix_apply]
    rw [hH.spectral_theorem, hdiag, AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one]
  · rintro ⟨v2, hv2, hDv⟩
    have hev : ∀ j, hH.eigenvalues j = v2 := by
      intro j
      have key : ∀ s : ℝ, (s • (1 : Matrix (Fin r) (Fin r) ℝ) - D).det = (s - v2) ^ r := by
        intro s
        rw [hDv, ← sub_smul, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
      have h1 := det_sub_eq_prod D hH (hH.eigenvalues j)
      have h0 : ∏ i, (hH.eigenvalues j - hH.eigenvalues i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (by simp)
      rw [h0, key] at h1
      have := pow_eq_zero_iff (n := r) (by omega) |>.1 h1
      linarith
    intro t _ ω
    rw [det_cone_eq D hH]
    simp only [hev]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_eq_zero_iff (by omega), sub_eq_zero]
    exact ⟨fun h _ => h.symm, fun h => (h ⟨0, hr⟩).symm⟩

/-- The hypothesis `r ≥ 1` cannot be dropped from the `CLOSURE_PLAN` form: for `r = 0` the
right side holds but the left side fails (`det` of the empty matrix is `1`). -/
theorem common_cone_target_false_r0 :
    ¬ ∀ (D : Matrix (Fin 0) (Fin 0) ℝ) (hD : D.PosDef),
      ((∀ t > (0 : ℝ), ∀ ω : ℝ, (-(ω ^ 2) • (1 : Matrix (Fin 0) (Fin 0) ℝ) + t • D).det = 0 ↔
        ∀ j, ω ^ 2 = t * hD.1.eigenvalues j) ↔
      ∃ v2 : ℝ, 0 < v2 ∧ D = v2 • (1 : Matrix (Fin 0) (Fin 0) ℝ)) := by
  intro h
  have hD : (0 : Matrix (Fin 0) (Fin 0) ℝ).PosDef := by
    refine ⟨by ext i; exact i.elim0, fun x hx => ?_⟩
    exact absurd (Finsupp.ext fun i => Fin.elim0 i) hx
  have := (h 0 hD).2 ⟨1, one_pos, by ext i; exact i.elim0⟩ 1 one_pos 0
  simp at this

end APEX.Archive.W081b

