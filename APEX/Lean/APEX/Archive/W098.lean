import APEX.Quantum.Diamond
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.MeanValue

open Matrix NormedSpace
open scoped Kronecker ComplexOrder

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-!
# FBS3R-W098#2: detuning/calibration budget, constant-Hamiltonian case

Archive claim (Prop. 1 of W098): `‖[U(T) − U₀(T)]P‖ ≤ ∫₀ᵀ e(t) dt =: ε_T`, `‖QU(T)P‖² ≤ ε_T²`,
`‖U_T − U_{0,T}‖◇ ≤ 2ε_T`. This file proves the **time-independent** case with `P = 1`
(`e(t) ≡ ‖E‖`, `ε_T = T‖E‖`). That is the closure-plan target `detuning_budget_const`.

* `norm_exp_sub_exp_le`: in a complete normed ℝ-algebra, if `‖e^{sx}‖, ‖e^{sy}‖ ≤ 1` on `[0,t]`,
  then `‖e^{tx} − e^{ty}‖ ≤ t‖x − y‖`. This is the Duhamel / mean-value argument with
  `φ(s) = e^{(t−s)y} e^{sx}` and `φ'(s) = e^{(t−s)y}(x − y)e^{sx}`, i.e. the algebra form of
  `APEX.Unified.Duhamel.norm_sub_le_of_contraction`.
* `norm_exp_detuning_le`: `‖e^{−iT(H₀+E)} − e^{−iTH₀}‖ ≤ T‖E‖` (ℓ²-operator norm) for
  Hermitian `H₀, E` and `T ≥ 0`. Unitarity of `e^{−isH}` comes from `exp_mem_unitary_of_mem_skewAdjoint`.
* `traceNorm_ketbra_sub_le`: `‖ψψ* − φφ*‖₁ ≤ ‖ψ − φ‖‖ψ + φ‖`, for arbitrary vectors. The
  proof uses the Helstrom formula and Cauchy–Schwarz.
* `psd_eq_sum_ketbra`: every `A ≥ 0` is a sum `Σ |w_i⟩⟨w_i|`.
* `vn_kron_mulVec_le`: `‖(A ⊗ 1)v‖ ≤ ‖A‖‖v‖`.
* `traceNorm_uch_sub_le`: for unitaries `W, V`, any ancilla and `A ≥ 0`,
  `‖(W⊗1)A(W⊗1)† − (V⊗1)A(V⊗1)†‖₁ ≤ 2‖W − V‖ tr A`.
* `diamondNormDist_uch_le`: `‖W·W† − V·V†‖◇ ≤ 2‖W − V‖`. This is the **standard** diamond
  norm (`APEX.Quantum.Diamond`).
* **`detuning_budget_const`**: `‖U − U₀‖ ≤ T‖E‖`, `diamondNormDist ≤ 2T‖E‖`, and
  `diamondDist ≤ 2T‖E‖`.

Not done: time-dependent `H(t)` (propagators of linear ODEs) with general `e(t)`, the code-space
projector `P` in the first inequality, and the leakage bound `‖QU(T)P‖² ≤ ε_T²`.
-/

namespace APEX.Archive.W098

section AlgebraDuhamel
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- **Duhamel/mean-value bound in a Banach algebra.** If `‖e^{s x}‖ ≤ 1`, `‖e^{s y}‖ ≤ 1` for
`s ∈ [0,t]`, then `‖e^{t x} − e^{t y}‖ ≤ t ‖x − y‖`. (Same argument as
`APEX.Unified.Duhamel.norm_sub_le_of_contraction`, for left multiplication.) -/
theorem norm_exp_sub_exp_le (x y : 𝔸) {t : ℝ} (ht : 0 ≤ t)
    (hx : ∀ s ∈ Set.Icc 0 t, ‖exp (s • x)‖ ≤ 1) (hy : ∀ s ∈ Set.Icc 0 t, ‖exp (s • y)‖ ≤ 1) :
    ‖exp (t • x) - exp (t • y)‖ ≤ t * ‖x - y‖ := by
  let φ : ℝ → 𝔸 := fun s => exp ((t - s) • y) * exp (s • x)
  have hd : ∀ s, HasDerivAt φ (exp ((t - s) • y) * (x - y) * exp (s • x)) s := by
    intro s
    have h1 : HasDerivAt (fun u : ℝ => exp ((t - u) • y)) (-(exp ((t - s) • y) * y)) s := by
      have := (hasDerivAt_exp_smul_const (𝕂 := ℝ) y (t - s)).scomp s
        ((hasDerivAt_id s).const_sub t)
      simpa [Function.comp_def] using this
    have h2 := hasDerivAt_exp_smul_const' (𝕂 := ℝ) x s
    convert h1.mul h2 using 1
    noncomm_ring
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment' (f := φ) (a := 0) (b := t)
    (C := ‖x - y‖) (fun s _ => (hd s).hasDerivWithinAt) (fun s hs => by
      have h1 := hy (t - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have h2 := hx s ⟨hs.1, hs.2.le⟩
      calc _ ≤ ‖exp ((t - s) • y)‖ * ‖x - y‖ * ‖exp (s • x)‖ := by
            refine (norm_mul_le _ _).trans ?_
            exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
        _ ≤ 1 * ‖x - y‖ * 1 := by gcongr
        _ = _ := by ring) t ⟨ht, le_rfl⟩
  rw [mul_comm]; simpa [φ] using hmv

end AlgebraDuhamel

section MatrixDetuning
open scoped Matrix.Norms.L2Operator
variable {n : Type} [Fintype n] [DecidableEq n]

theorem smul_eq_real_smul (T : ℝ) (M : Matrix n n ℂ) :
    (-(Complex.I * T)) • M = T • ((-Complex.I) • M) := by
  ext i j; simp [Matrix.smul_apply]; ring

theorem exp_skew_mem_unitary {H : Matrix n n ℂ} (hH : H.IsHermitian) (s : ℝ) :
    exp (s • ((-Complex.I) • H)) ∈ unitary (Matrix n n ℂ) := by
  have hskew : s • ((-Complex.I) • H) ∈ skewAdjoint (Matrix n n ℂ) := by
    rw [skewAdjoint.mem_iff, star_smul, star_smul, star_eq_conjTranspose, hH.eq]
    simp [Complex.conj_I]
  let : NormedAlgebra ℚ (Matrix n n ℂ) :=
    { (inferInstance : Algebra ℚ (Matrix n n ℂ)) with
      norm_smul_le := fun q A => by
        rw [← Rat.cast_smul_eq_qsmul ℂ q A, norm_smul]
        simp only [Complex.norm_ratCast]
        rw [← Rat.norm_cast_real, Real.norm_eq_abs] }
  exact exp_mem_unitary_of_mem_skewAdjoint hskew

theorem norm_exp_skew_le [Nonempty n] {H : Matrix n n ℂ} (hH : H.IsHermitian) (s : ℝ) :
    ‖exp (s • ((-Complex.I) • H))‖ ≤ 1 :=
  le_of_eq (CStarRing.norm_of_mem_unitary (exp_skew_mem_unitary hH s))

/-- **Constant-Hamiltonian detuning bound** (operator norm):
`‖e^{−iT(H₀+E)} − e^{−iTH₀}‖ ≤ T ‖E‖` for Hermitian `H₀, E` and `T ≥ 0`. -/
theorem norm_exp_detuning_le [Nonempty n] {H₀ E : Matrix n n ℂ} (hH : H₀.IsHermitian)
    (hE : E.IsHermitian) {T : ℝ} (hT : 0 ≤ T) :
    ‖exp ((-(Complex.I * T)) • (H₀ + E)) - exp ((-(Complex.I * T)) • H₀)‖ ≤ T * ‖E‖ := by
  rw [smul_eq_real_smul, smul_eq_real_smul]
  have h := norm_exp_sub_exp_le ((-Complex.I) • (H₀ + E)) ((-Complex.I) • H₀) hT
    (fun s _ => norm_exp_skew_le (hH.add hE) s) (fun s _ => norm_exp_skew_le hH s)
  have e : (-Complex.I) • (H₀ + E) - (-Complex.I) • H₀ = (-Complex.I) • E := by
    rw [smul_add, add_sub_cancel_left]
  rw [e, norm_smul, norm_neg, Complex.norm_I, one_mul] at h
  exact h

end MatrixDetuning

section RankTwo
open APEX.Quantum
variable {N : Type} [Fintype N] [DecidableEq N]

/-- Euclidean norm of a vector. -/
noncomputable def vn (v : N → ℂ) : ℝ := ‖(WithLp.toLp 2 v : EuclideanSpace ℂ N)‖

theorem vn_sq (v : N → ℂ) : vn v ^ 2 = (star v ⬝ᵥ v).re := by
  rw [vn, EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [Complex.star_def]

theorem re_dot_le (b c : N → ℂ) : (star b ⬝ᵥ c).re ≤ vn b * vn c := by
  have h := re_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 b : EuclideanSpace ℂ N) (WithLp.toLp 2 c)
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
  exact h

theorem vn_mulVec_unitary {S : Matrix N N ℂ} (hS : Sᴴ * S = 1) (a : N → ℂ) :
    vn (S *ᵥ a) = vn a := by
  have h : vn (S *ᵥ a) ^ 2 = vn a ^ 2 := by
    rw [vn_sq, vn_sq, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hS, one_mulVec]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h


/-- **Rank-two trace-norm bound**: `‖ψψ* − φφ*‖₁ ≤ ‖ψ − φ‖ ‖ψ + φ‖` for arbitrary vectors. -/
theorem traceNorm_ketbra_sub_le (ψ φ : N → ℂ) :
    traceNorm (ketbra ψ - ketbra φ) ≤ vn (ψ - φ) * vn (ψ + φ) := by
  set a := ψ - φ
  set b := ψ + φ
  have hX : (ketbra ψ - ketbra φ).IsHermitian := (ketbra_posSemidef ψ).1.sub (ketbra_posSemidef φ).1
  have hdec : ketbra ψ - ketbra φ = (1 / 2 : ℂ) • (vecMulVec a (star b) + vecMulVec b (star a)) := by
    ext i j; simp [a, b, ketbra, vecMulVec_apply]; ring
  set P := posProj hX
  have hP : IsProjector P := posProj_isProjector hX
  set S : Matrix N N ℂ := (2 : ℂ) • P - 1
  have hSh : Sᴴ = S := by
    simp [S, conjTranspose_sub, conjTranspose_smul, hP.1]
  have hSS : Sᴴ * S = 1 := by
    rw [hSh]
    simp only [S, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, hP.2,
      Matrix.one_mul, Matrix.mul_one, smul_smul]
    simp only [two_smul]; abel
  have htr : (trace (P * (ketbra ψ - ketbra φ)) - trace ((1 - P) * (ketbra ψ - ketbra φ))) =
      trace (S * (ketbra ψ - ketbra φ)) := by
    simp only [S, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, trace_sub, trace_smul,
      smul_eq_mul]
    ring
  have t1 : trace (S * vecMulVec a (star b)) = star b ⬝ᵥ (S *ᵥ a) := by
    rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]
  have t2 : trace (S * vecMulVec b (star a)) = star (star b ⬝ᵥ (S *ᵥ a)) := by
    rw [mul_vecMulVec, trace_vecMulVec, star_dotProduct, star_star, star_mulVec, hSh,
      ← dotProduct_mulVec, dotProduct_comm]
  rw [← helstrom_posProj hX, htr, hdec, Matrix.mul_smul, Matrix.mul_add, trace_smul, trace_add,
    t1, t2, smul_eq_mul]
  have hre : ((1 / 2 : ℂ) * (star b ⬝ᵥ (S *ᵥ a) + star (star b ⬝ᵥ (S *ᵥ a)))).re =
      (star b ⬝ᵥ (S *ᵥ a)).re := by
    simp [Complex.mul_re, Complex.star_def]; ring
  rw [hre]
  calc _ ≤ vn b * vn (S *ᵥ a) := re_dot_le _ _
    _ = vn a * vn b := by rw [vn_mulVec_unitary hSS]; ring

end RankTwo

section UnitaryChannels
open APEX.Quantum APEX.Quantum.Diamond
open scoped Matrix.Norms.L2Operator

theorem vn_sq' {N : Type} [Fintype N] (v : N → ℂ) : vn v ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  rw [vn, EuclideanSpace.norm_sq_eq]

theorem vn_add_le {N : Type} [Fintype N] (v w : N → ℂ) : vn (v + w) ≤ vn v + vn w := by
  unfold vn; rw [WithLp.toLp_add]; exact norm_add_le _ _

theorem vn_mulVec_le {N : Type} [Fintype N] [DecidableEq N] (A : Matrix N N ℂ) (v : N → ℂ) :
    vn (A *ᵥ v) ≤ ‖A‖ * vn v := l2_opNorm_mulVec A (WithLp.toLp 2 v)

theorem vn_kron_mulVec_le {n k : Type} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    (A : Matrix n n ℂ) (v : n × k → ℂ) :
    vn ((A ⊗ₖ (1 : Matrix k k ℂ)) *ᵥ v) ≤ ‖A‖ * vn v := by
  have hcol : ∀ x a, ((A ⊗ₖ (1 : Matrix k k ℂ)) *ᵥ v) (x, a) = (A *ᵥ fun y => v (y, a)) x := by
    intro x a
    simp [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply]
  have hsq : vn ((A ⊗ₖ (1 : Matrix k k ℂ)) *ᵥ v) ^ 2 ≤ (‖A‖ * vn v) ^ 2 := by
    have L : ∀ F : n × k → ℂ, ∑ p, ‖F p‖ ^ 2 = ∑ a, ∑ x, ‖F (x, a)‖ ^ 2 := by
      intro F; rw [Fintype.sum_prod_type, Finset.sum_comm]
    rw [vn_sq', mul_pow, vn_sq', L, L, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    simp only [hcol]
    have h1 := vn_mulVec_le A (fun y => v (y, a))
    have h2 := pow_le_pow_left₀ (by unfold vn; positivity) h1 2
    rw [vn_sq', mul_pow, vn_sq'] at h2
    exact h2
  exact (pow_le_pow_iff_left₀ (by unfold vn; positivity) (by unfold vn; positivity)
    two_ne_zero).1 hsq

/-- Positive matrices are sums of rank-one projections `Σ_i |w_i⟩⟨w_i|`. -/
theorem psd_eq_sum_ketbra {N : Type} [Fintype N] [DecidableEq N] {A : Matrix N N ℂ}
    (hA : A.PosSemidef) : ∃ w : N → N → ℂ, A = ∑ i, ketbra (w i) := by
  set U : Matrix N N ℂ := (hA.1.eigenvectorUnitary : Matrix N N ℂ)
  refine ⟨fun i a => U a i * ((Real.sqrt (hA.1.eigenvalues i) : ℝ) : ℂ), ?_⟩
  conv_lhs => rw [hA.1.spectral_theorem, Unitary.conjStarAlgAut_apply]
  ext a b
  simp only [Matrix.mul_apply, diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Matrix.sum_apply, ketbra, vecMulVec_apply,
    Pi.star_apply, star_mul', Complex.star_def, Complex.conj_ofReal, Function.comp_apply,
    star_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := Real.mul_self_sqrt (hA.eigenvalues_nonneg i)
  have h' : (((Real.sqrt (hA.1.eigenvalues i)) : ℝ) : ℂ) * ((Real.sqrt (hA.1.eigenvalues i) : ℝ) : ℂ)
      = ((hA.1.eigenvalues i : ℝ) : ℂ) := by rw [← Complex.ofReal_mul, h]
  have e : (RCLike.ofReal (hA.1.eigenvalues i) : ℂ) = ((hA.1.eigenvalues i : ℝ) : ℂ) := rfl
  rw [e, ← h']
  ring

/-- The unitary channel `ρ ↦ W ρ Wᴴ`. -/
def uch {n : Type} [Fintype n] (W : Matrix n n ℂ) : Matrix n n ℂ → Matrix n n ℂ :=
  krausMap (fun _ : Unit => W)

theorem uch_isKraus {n : Type} [Fintype n] [DecidableEq n] {W : Matrix n n ℂ}
    (hW : W ∈ unitary (Matrix n n ℂ)) : IsKrausChannel (uch W) :=
  ⟨Unit, inferInstance, fun _ => W, by
    rw [Fintype.sum_unique, ← star_eq_conjTranspose]; exact hW.1, rfl⟩

theorem krausMap_sum {m n ι κ : Type} [Fintype m] [Fintype n] [Fintype ι] [Fintype κ]
    (K : ι → Matrix m n ℂ) (X : κ → Matrix n n ℂ) :
    krausMap K (∑ j, X j) = ∑ j, krausMap K (X j) := by
  simp only [krausMap, Matrix.mul_sum, Matrix.sum_mul]; rw [Finset.sum_comm]

/-- Positive-input bound for unitary channels, any ancilla:
`‖(W⊗1)A(W⊗1)ᴴ − (V⊗1)A(V⊗1)ᴴ‖₁ ≤ 2 ‖W − V‖ tr A`. -/
theorem traceNorm_uch_sub_le {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    {W V : Matrix n n ℂ} (hW : W ∈ unitary (Matrix n n ℂ)) (hV : V ∈ unitary (Matrix n n ℂ))
    (k : Type) [Fintype k] [DecidableEq k] (A : Matrix (n × k) (n × k) ℂ) (hA : A.PosSemidef) :
    traceNorm (ampliate (uch W) k A - ampliate (uch V) k A) ≤ 2 * ‖W - V‖ * (trace A).re := by
  obtain ⟨w, rfl⟩ := psd_eq_sum_ketbra hA
  have hamp : ∀ Z : Matrix n n ℂ, ampliate (uch Z) k (∑ i, ketbra (w i)) =
      ∑ i, ketbra ((Z ⊗ₖ (1 : Matrix k k ℂ)) *ᵥ w i) := by
    intro Z
    rw [uch, ampliate_krausMap, krausMap_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [krausMap_ketbra, Fintype.sum_unique]
  have hWn : ‖W‖ = 1 := CStarRing.norm_of_mem_unitary hW
  have hVn : ‖V‖ = 1 := CStarRing.norm_of_mem_unitary hV
  rw [hamp, hamp, ← Finset.sum_sub_distrib]
  refine (traceNorm_sum_le _ _ fun i _ =>
    (ketbra_posSemidef _).1.sub (ketbra_posSemidef _).1).trans ?_
  rw [trace_sum, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  set X := (W ⊗ₖ (1 : Matrix k k ℂ))
  set Y := (V ⊗ₖ (1 : Matrix k k ℂ))
  refine (traceNorm_ketbra_sub_le _ _).trans ?_
  have e1 : X *ᵥ w i - Y *ᵥ w i = ((W - V) ⊗ₖ (1 : Matrix k k ℂ)) *ᵥ w i := by
    rw [← sub_mulVec]; congr 1; ext p q; simp [X, Y, kroneckerMap_apply, sub_mul]
  have b1 : vn (X *ᵥ w i - Y *ᵥ w i) ≤ ‖W - V‖ * vn (w i) := by
    rw [e1]; exact vn_kron_mulVec_le _ _
  have b2 : vn (X *ᵥ w i + Y *ᵥ w i) ≤ 2 * vn (w i) := by
    refine (vn_add_le _ _).trans ?_
    have := vn_kron_mulVec_le W (w i)
    have := vn_kron_mulVec_le V (w i)
    rw [hWn] at *; rw [hVn] at *; linarith
  have hv0 : 0 ≤ vn (w i) := by unfold vn; positivity
  have hvs := vn_sq (w i)
  rw [trace_ketbra, ← hvs]
  calc _ ≤ (‖W - V‖ * vn (w i)) * (2 * vn (w i)) :=
        mul_le_mul b1 b2 (by unfold vn; positivity) (by positivity)
    _ = _ := by ring

/-- `‖Φ_W − Φ_V‖◇ ≤ 2 ‖W − V‖` (standard diamond norm; hence also the density-input value). -/
theorem diamondNormDist_uch_le {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    {W V : Matrix n n ℂ} (hW : W ∈ unitary (Matrix n n ℂ)) (hV : V ∈ unitary (Matrix n n ℂ)) :
    diamondNormDist (uch W) (uch V) ≤ 2 * ‖W - V‖ :=
  stabNorm_le n (traceNorm_ampliate_sub_le (uch_isKraus hW) (uch_isKraus hV) _
    (fun k _ _ A hA => traceNorm_uch_sub_le hW hV k A hA) n) (by positivity)

end UnitaryChannels

section Budget
open APEX.Quantum APEX.Quantum.Diamond
open scoped Matrix.Norms.L2Operator
variable {n : Type} [Fintype n] [DecidableEq n]

/-- **FBS3R-W098#2, constant-Hamiltonian case** (`APEX.Quantum.detuning_budget_const` of the
closure plan). For Hermitian `H₀, E` and `T ≥ 0`, with `U = e^{−iT(H₀+E)}`, `U₀ = e^{−iTH₀}`
(operator norm `‖·‖` = ℓ²-operator norm):
`‖U − U₀‖ ≤ T‖E‖`, the standard diamond distance `‖U·U† − U₀·U₀†‖◇ ≤ 2T‖E‖`, and hence also the
density-input `diamondDist ≤ 2T‖E‖`. -/
theorem detuning_budget_const [Nonempty n] {H₀ E : Matrix n n ℂ} (hH : H₀.IsHermitian)
    (hE : E.IsHermitian) {T : ℝ} (hT : 0 ≤ T) :
    ‖exp ((-(Complex.I * T)) • (H₀ + E)) - exp ((-(Complex.I * T)) • H₀)‖ ≤ T * ‖E‖ ∧
    diamondNormDist (uch (exp ((-(Complex.I * T)) • (H₀ + E))))
      (uch (exp ((-(Complex.I * T)) • H₀))) ≤ 2 * T * ‖E‖ ∧
    diamondDist (uch (exp ((-(Complex.I * T)) • (H₀ + E))))
      (uch (exp ((-(Complex.I * T)) • H₀))) ≤ 2 * T * ‖E‖ := by
  have h1 := norm_exp_detuning_le hH hE hT
  have hU : exp ((-(Complex.I * T)) • (H₀ + E)) ∈ unitary (Matrix n n ℂ) := by
    rw [smul_eq_real_smul]; exact exp_skew_mem_unitary (hH.add hE) T
  have hU0 : exp ((-(Complex.I * T)) • H₀) ∈ unitary (Matrix n n ℂ) := by
    rw [smul_eq_real_smul]; exact exp_skew_mem_unitary hH T
  have h2 : diamondNormDist (uch (exp ((-(Complex.I * T)) • (H₀ + E))))
      (uch (exp ((-(Complex.I * T)) • H₀))) ≤ 2 * T * ‖E‖ := by
    refine (diamondNormDist_uch_le hU hU0).trans ?_
    linarith
  exact ⟨h1, h2, (diamondDist_le_diamondNormDist (uch_isKraus hU) (uch_isKraus hU0)).trans h2⟩

end Budget

end APEX.Archive.W098

