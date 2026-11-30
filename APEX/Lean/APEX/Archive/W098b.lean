import APEX.Archive.W098
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open Matrix Set
open scoped Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

/-!
# FBS3R-W098#2 (Prop. 1): the detuning/calibration budget for time-dependent Hamiltonians

Paper (W098, Prop. 1): let `H₀(t)` preserve the code space `𝒞 = ran P`, let `H(t) = H₀(t) + E(t)`
with self-adjoint `E(t)` and `‖E(t)‖ ≤ e(t)`. Then
`‖[U(T) − U₀(T)]P‖ ≤ ∫₀ᵀ e =: ε_T`, `‖QU(T)P‖² ≤ ε_T²` and `‖𝒰_T − 𝒰_{0,T}‖◇ ≤ 2ε_T`.

Here the propagators are arbitrary solutions of the Schrödinger equations on `[0,T]`:
`U(0) = U₀(0) = 1`, `U, U₀` continuous on `[0,T]`, with **right** derivatives
`U'(t) = −i(H₀(t)+E(t))U(t)`, `U₀'(t) = −iH₀(t)U₀(t)` at every `t ∈ [0,T)`. Right derivatives make
the statement cover piecewise-continuous (e.g. piecewise-constant, right-continuous) Hamiltonians;
no continuity of `H₀, E` is assumed at all. The majorant `e` is assumed continuous (it enters only
through `t ↦ ∫₀ᵗ e`). Norm: ℓ²-operator norm. Diamond norm: the standard one of
`APEX.Quantum.Diamond` (`diamondNormDist`, ancilla of the input dimension).

## Proved
* `norm_sub_le_integral`: `‖F(T) − F(0)‖ ≤ ∫₀ᵀ e` when `‖F'(t)‖ ≤ e(t)` (right derivatives).
* `star_mul_self_eq_one`, `mem_unitary`: Schrödinger solutions with Hermitian generator are unitary.
* `duhamel_P`: **refined Duhamel bound** `‖(U(T) − U₀(T))P‖ ≤ ∫₀ᵀ e` whenever
  `‖E(t)U₀(t)P‖ ≤ e(t)` (any matrix `P`); via `F(t) = U(t)†U₀(t)P`, `F' = i U†EU₀P`.
* `code_preserved`: if `P` is an orthogonal projector and `QH₀(t)P = 0` (`Q = 1 − P`) then
  `QU₀(t)P = 0` for `t ∈ [0,T]` (via `G = U₀†QU₀P`, `G' = iU₀†[H₀,Q]U₀P = 0`).
* **`detuning_budget`** (Prop. 1, exact): under `‖E(t)‖ ≤ e(t)`,
  (1) `‖(U(T) − U₀(T))P‖ ≤ ε_T`, (2) `‖QU(T)P‖² ≤ ε_T²`, (3) `‖𝒰_T − 𝒰_{0,T}‖◇ ≤ 2ε_T`
  (standard diamond norm), and also the density-input `diamondDist ≤ 2ε_T`; in fact
  `‖U(T) − U₀(T)‖ ≤ ε_T` without `P`.
* `exp_propagator`: `t ↦ exp(−itH)` satisfies the hypotheses (so they are not vacuous;
  constant pieces are the case of `APEX.Archive.W098.detuning_budget_const`).

Not assumed / not done: existence of the propagators for a given measurable `H(t)` (the claim
presupposes them; for the piecewise-constant case they are products of exponentials).
-/

namespace APEX.Archive.W098b

open APEX.Archive.W098 APEX.Quantum APEX.Quantum.Diamond

variable {n : Type} [Fintype n] [DecidableEq n]

/-- **Integral mean-value bound** (one-sided derivatives). -/
theorem norm_sub_le_integral {F F' : ℝ → Matrix n n ℂ} {e : ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hF : ContinuousOn F (Icc 0 T)) (hF' : ∀ t ∈ Ico 0 T, HasDerivWithinAt F (F' t) (Ici t) t)
    (he : Continuous e) (hb : ∀ t ∈ Ico 0 T, ‖F' t‖ ≤ e t) :
    ‖F T - F 0‖ ≤ ∫ t in (0 : ℝ)..T, e t := by
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := fun t => F t - F 0)
    (hF.sub continuousOn_const) (fun t ht => (hF' t ht).sub_const (F 0))
    (B := fun x => ∫ t in (0 : ℝ)..x, e t) (B' := e) (by simp)
    (fun x => (he.integral_hasStrictDerivAt 0 x).hasDerivAt) hb
  exact h ⟨hT, le_rfl⟩

lemma star_neg_I_smul (X : Matrix n n ℂ) : star ((-Complex.I) • X) = Complex.I • star X := by
  rw [star_smul]; congr 1

/-- Solutions of `U' = −iHU`, `U(0) = 1` with Hermitian `H` satisfy `U†U = 1` on `[0,T]`. -/
theorem star_mul_self_eq_one {H U : ℝ → Matrix n n ℂ} {T : ℝ}
    (hH : ∀ t ∈ Ico 0 T, (H t).IsHermitian) (hU0 : U 0 = 1) (hUc : ContinuousOn U (Icc 0 T))
    (hU : ∀ t ∈ Ico 0 T, HasDerivWithinAt U ((-Complex.I) • (H t * U t)) (Ici t) t) :
    ∀ t ∈ Icc 0 T, star (U t) * U t = 1 := by
  intro t ht
  have hG : ∀ s ∈ Ico 0 T, HasDerivWithinAt (fun s => star (U s) * U s) 0 (Ici s) s := by
    intro s hs
    have h2 := ((hU s hs).star).mul (hU s hs)
    convert h2 using 1
    have hHs : star (H s) = H s := (hH s hs).eq
    rw [star_neg_I_smul, star_mul, hHs, smul_mul_assoc, mul_smul_comm,
      Matrix.mul_assoc (star (U s)) (H s) (U s), neg_smul, add_neg_cancel]
  have hGc : ContinuousOn (fun s => star (U s) * U s) (Icc 0 T) := hUc.star.mul hUc
  have h := norm_image_sub_le_of_norm_deriv_right_le_segment hGc hG (C := 0)
    (fun _ _ => by simp) t ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
  rw [h, hU0, star_one, Matrix.mul_one]

theorem mem_unitary {H U : ℝ → Matrix n n ℂ} {T : ℝ}
    (hH : ∀ t ∈ Ico 0 T, (H t).IsHermitian) (hU0 : U 0 = 1) (hUc : ContinuousOn U (Icc 0 T))
    (hU : ∀ t ∈ Ico 0 T, HasDerivWithinAt U ((-Complex.I) • (H t * U t)) (Ici t) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) : U t ∈ unitary (Matrix n n ℂ) := by
  have h := star_mul_self_eq_one hH hU0 hUc hU t ht
  exact Unitary.mem_iff.2 ⟨h, mul_eq_one_comm.1 h⟩

/-- **Refined Duhamel bound**: `‖(U(T) − U₀(T))P‖ ≤ ∫₀ᵀ e` if `‖E(t)U₀(t)P‖ ≤ e(t)`. -/
theorem duhamel_P [Nonempty n] {H₀ E U U₀ : ℝ → Matrix n n ℂ} {T : ℝ} (hT : 0 ≤ T)
    (hH₀ : ∀ t ∈ Ico 0 T, (H₀ t).IsHermitian) (hE : ∀ t ∈ Ico 0 T, (E t).IsHermitian)
    (hU1 : U 0 = 1) (hU01 : U₀ 0 = 1)
    (hUc : ContinuousOn U (Icc 0 T)) (hU0c : ContinuousOn U₀ (Icc 0 T))
    (hU : ∀ t ∈ Ico 0 T, HasDerivWithinAt U ((-Complex.I) • ((H₀ t + E t) * U t)) (Ici t) t)
    (hU₀ : ∀ t ∈ Ico 0 T, HasDerivWithinAt U₀ ((-Complex.I) • (H₀ t * U₀ t)) (Ici t) t)
    (P : Matrix n n ℂ) {e : ℝ → ℝ} (he : Continuous e)
    (hb : ∀ t ∈ Ico 0 T, ‖E t * U₀ t * P‖ ≤ e t) :
    ‖(U T - U₀ T) * P‖ ≤ ∫ t in (0 : ℝ)..T, e t := by
  have hHE : ∀ t ∈ Ico 0 T, (H₀ t + E t).IsHermitian := fun t ht => (hH₀ t ht).add (hE t ht)
  have uU : ∀ t ∈ Icc 0 T, U t ∈ unitary (Matrix n n ℂ) := fun t ht => mem_unitary hHE hU1 hUc hU ht
  set F : ℝ → Matrix n n ℂ := fun t => star (U t) * U₀ t * P
  have hF : ∀ t ∈ Ico 0 T, HasDerivWithinAt F (Complex.I • (star (U t) * E t * U₀ t * P))
      (Ici t) t := by
    intro t ht
    have h2 := (((hU t ht).star).mul (hU₀ t ht)).mul_const P
    convert h2 using 1
    have h1 : star (H₀ t + E t) = H₀ t + E t := (hHE t ht).eq
    rw [star_neg_I_smul, star_mul, h1, smul_mul_assoc, mul_smul_comm, neg_smul,
      ← sub_eq_add_neg, ← smul_sub, smul_mul_assoc]
    congr 1
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, Matrix.sub_mul]
    abel
  have hFc : ContinuousOn F (Icc 0 T) := (hUc.star.mul hU0c).mul continuousOn_const
  have hmain := norm_sub_le_integral hT hFc hF he (fun t ht => by
    have hUt := uU t (Ico_subset_Icc_self ht)
    rw [norm_smul, Complex.norm_I, one_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    refine (norm_mul_le _ _).trans ?_
    rw [CStarRing.norm_of_mem_unitary (Unitary.star_mem hUt), one_mul, ← Matrix.mul_assoc]
    exact hb t ht)
  have hUT := uU T ⟨hT, le_rfl⟩
  have e1 : (U T - U₀ T) * P = U T * (F 0 - F T) := by
    simp only [F, hU1, hU01, star_one, Matrix.one_mul, Matrix.mul_sub, ← Matrix.mul_assoc,
      Unitary.mul_star_self_of_mem hUT, Matrix.sub_mul]
  rw [e1]
  refine (norm_mul_le _ _).trans ?_
  rw [CStarRing.norm_of_mem_unitary hUT, one_mul, norm_sub_rev]
  exact hmain

lemma norm_proj_le [Nonempty n] {Q : Matrix n n ℂ} (hQh : star Q = Q) (hQ : Q * Q = Q) :
    ‖Q‖ ≤ 1 := by
  have h := CStarRing.norm_star_mul_self (x := Q)
  rw [hQh, hQ] at h
  by_contra hc
  push Not at hc
  nlinarith [norm_nonneg Q]

/-- **Code preservation**: if `P` is an orthogonal projector and `H₀(t)` preserves `ran P`
(`(1 − P)H₀(t)P = 0`), then the ideal propagator does not leak: `(1 − P)U₀(t)P = 0`. -/
theorem code_preserved {H₀ U₀ : ℝ → Matrix n n ℂ} {T : ℝ}
    (hH₀ : ∀ t ∈ Ico 0 T, (H₀ t).IsHermitian) (hU01 : U₀ 0 = 1)
    (hU0c : ContinuousOn U₀ (Icc 0 T))
    (hU₀ : ∀ t ∈ Ico 0 T, HasDerivWithinAt U₀ ((-Complex.I) • (H₀ t * U₀ t)) (Ici t) t)
    {P : Matrix n n ℂ} (hPh : star P = P) (hP : P * P = P)
    (hpres : ∀ t ∈ Ico 0 T, (1 - P) * H₀ t * P = 0) :
    ∀ t ∈ Icc 0 T, (1 - P) * U₀ t * P = 0 := by
  intro t ht
  set Q : Matrix n n ℂ := 1 - P
  have hcomm : ∀ s ∈ Ico 0 T, H₀ s * Q = Q * H₀ s := by
    intro s hs
    have h1 := hpres s hs
    have h2 : P * H₀ s * Q = 0 := by
      have := congrArg star h1
      have hHs : star (H₀ s) = H₀ s := (hH₀ s hs).eq
      rw [star_mul, star_mul, star_zero, hPh, hHs, star_sub, star_one, hPh,
        ← Matrix.mul_assoc] at this
      exact this
    have e1 : H₀ s * Q = Q * H₀ s * Q := by
      have : H₀ s * Q = (P + Q) * H₀ s * Q := by simp [Q]
      rw [this, Matrix.add_mul, Matrix.add_mul, h2, zero_add]
    have e2 : Q * H₀ s = Q * H₀ s * Q := by
      have : Q * H₀ s = Q * H₀ s * (P + Q) := by simp [Q]
      conv_lhs => rw [this]
      rw [Matrix.mul_add, h1, zero_add]
    rw [e1, ← e2]
  set G : ℝ → Matrix n n ℂ := fun s => star (U₀ s) * Q * U₀ s * P
  have hG : ∀ s ∈ Ico 0 T, HasDerivWithinAt G 0 (Ici s) s := by
    intro s hs
    have h2 := ((((hU₀ s hs).star).mul_const Q).mul (hU₀ s hs)).mul_const P
    convert h2 using 1
    have hHs : star (H₀ s) = H₀ s := (hH₀ s hs).eq
    rw [star_neg_I_smul, star_mul, hHs]
    simp only [smul_mul_assoc, mul_smul_comm, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (H₀ s) Q, hcomm s hs, Matrix.mul_assoc Q (H₀ s)]
    simp
  have hGc : ContinuousOn G (Icc 0 T) :=
    (((hU0c.star.mul continuousOn_const).mul hU0c).mul continuousOn_const)
  have h := norm_image_sub_le_of_norm_deriv_right_le_segment hGc hG (C := 0)
    (fun _ _ => by simp) t ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
  have hG0 : G 0 = 0 := by simp [G, hU01, Q, Matrix.sub_mul, hP]
  have hUt : U₀ t * star (U₀ t) = 1 :=
    mul_eq_one_comm.1 (star_mul_self_eq_one hH₀ hU01 hU0c hU₀ t ht)
  calc Q * U₀ t * P = U₀ t * star (U₀ t) * Q * U₀ t * P := by rw [hUt, Matrix.one_mul]
    _ = U₀ t * G t := by simp only [G, Matrix.mul_assoc]
    _ = 0 := by rw [h, hG0, Matrix.mul_zero]

/-- **FBS3R-W098#2, Prop. 1 (time-dependent detuning/calibration budget).**
Hypotheses: `H₀(t), E(t)` Hermitian on `[0,T)`, `P` an orthogonal projector with
`(1 − P)H₀(t)P = 0` (`H₀` preserves the code space), `U, U₀` the Schrödinger propagators of
`H₀ + E` and `H₀` (`U(0) = U₀(0) = 1`, continuous on `[0,T]`, right derivatives on `[0,T)`),
`e` continuous with `‖E(t)‖ ≤ e(t)`. With `ε_T = ∫₀ᵀ e`:
`‖(U(T) − U₀(T))P‖ ≤ ε_T`, `‖(1 − P)U(T)P‖² ≤ ε_T²`, `‖𝒰_T − 𝒰_{0,T}‖◇ ≤ 2ε_T` (standard diamond
norm), `diamondDist ≤ 2ε_T`, and also `‖U(T) − U₀(T)‖ ≤ ε_T`. -/
theorem detuning_budget [Nonempty n] {H₀ E U U₀ : ℝ → Matrix n n ℂ} {T : ℝ} (hT : 0 ≤ T)
    (hH₀ : ∀ t ∈ Ico 0 T, (H₀ t).IsHermitian) (hE : ∀ t ∈ Ico 0 T, (E t).IsHermitian)
    (hU1 : U 0 = 1) (hU01 : U₀ 0 = 1)
    (hUc : ContinuousOn U (Icc 0 T)) (hU0c : ContinuousOn U₀ (Icc 0 T))
    (hU : ∀ t ∈ Ico 0 T, HasDerivWithinAt U ((-Complex.I) • ((H₀ t + E t) * U t)) (Ici t) t)
    (hU₀ : ∀ t ∈ Ico 0 T, HasDerivWithinAt U₀ ((-Complex.I) • (H₀ t * U₀ t)) (Ici t) t)
    {P : Matrix n n ℂ} (hPh : star P = P) (hP : P * P = P)
    (hpres : ∀ t ∈ Ico 0 T, (1 - P) * H₀ t * P = 0)
    {e : ℝ → ℝ} (he : Continuous e) (hb : ∀ t ∈ Ico 0 T, ‖E t‖ ≤ e t) :
    ‖(U T - U₀ T) * P‖ ≤ ∫ t in (0 : ℝ)..T, e t ∧
    ‖(1 - P) * U T * P‖ ^ 2 ≤ (∫ t in (0 : ℝ)..T, e t) ^ 2 ∧
    diamondNormDist (uch (U T)) (uch (U₀ T)) ≤ 2 * ∫ t in (0 : ℝ)..T, e t ∧
    diamondDist (uch (U T)) (uch (U₀ T)) ≤ 2 * ∫ t in (0 : ℝ)..T, e t ∧
    ‖U T - U₀ T‖ ≤ ∫ t in (0 : ℝ)..T, e t := by
  have hHE : ∀ t ∈ Ico 0 T, (H₀ t + E t).IsHermitian := fun t ht => (hH₀ t ht).add (hE t ht)
  have uU0 : ∀ t ∈ Icc 0 T, U₀ t ∈ unitary (Matrix n n ℂ) :=
    fun t ht => mem_unitary hH₀ hU01 hU0c hU₀ ht
  have hPn : ‖P‖ ≤ 1 := norm_proj_le hPh hP
  -- general bound with an arbitrary right factor
  have gen : ∀ X : Matrix n n ℂ, ‖X‖ ≤ 1 → ‖(U T - U₀ T) * X‖ ≤ ∫ t in (0 : ℝ)..T, e t := by
    intro X hX
    refine duhamel_P hT hH₀ hE hU1 hU01 hUc hU0c hU hU₀ X he (fun t ht => ?_)
    calc ‖E t * U₀ t * X‖ ≤ ‖E t * U₀ t‖ * ‖X‖ := norm_mul_le _ _
      _ ≤ ‖E t‖ * ‖U₀ t‖ * 1 := by gcongr; exact norm_mul_le _ _
      _ = ‖E t‖ := by rw [CStarRing.norm_of_mem_unitary (uU0 t (Ico_subset_Icc_self ht))]; ring
      _ ≤ e t := hb t ht
  have h1 := gen P hPn
  have hfull : ‖U T - U₀ T‖ ≤ ∫ t in (0 : ℝ)..T, e t := by
    simpa using gen 1 (by rw [CStarRing.norm_one])
  have hε : 0 ≤ ∫ t in (0 : ℝ)..T, e t := (norm_nonneg _).trans hfull
  -- leakage
  have hleak : (1 - P) * U₀ T * P = 0 :=
    code_preserved hH₀ hU01 hU0c hU₀ hPh hP hpres T ⟨hT, le_rfl⟩
  have hQ : ‖(1 - P) * U T * P‖ ≤ ∫ t in (0 : ℝ)..T, e t := by
    have e1 : (1 - P) * U T * P = (1 - P) * ((U T - U₀ T) * P) := by
      rw [Matrix.sub_mul (U T), Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hleak,
        sub_zero]
    have hQn : ‖(1 - P : Matrix n n ℂ)‖ ≤ 1 := norm_proj_le
      (by rw [star_sub, star_one, hPh]) (by
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
          Matrix.one_mul, hP, sub_self, sub_zero])
    rw [e1]
    refine (norm_mul_le _ _).trans ?_
    calc ‖(1 - P : Matrix n n ℂ)‖ * ‖(U T - U₀ T) * P‖ ≤ 1 * ∫ t in (0 : ℝ)..T, e t :=
          mul_le_mul hQn h1 (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have h2 := pow_le_pow_left₀ (norm_nonneg _) hQ 2
  -- diamond
  have uUT := mem_unitary hHE hU1 hUc hU (t := T) ⟨hT, le_rfl⟩
  have uU0T := uU0 T ⟨hT, le_rfl⟩
  have h3 : diamondNormDist (uch (U T)) (uch (U₀ T)) ≤ 2 * ∫ t in (0 : ℝ)..T, e t :=
    (diamondNormDist_uch_le uUT uU0T).trans (by linarith)
  exact ⟨h1, h2, h3,
    (diamondDist_le_diamondNormDist (uch_isKraus uUT) (uch_isKraus uU0T)).trans h3, hfull⟩

/-- Non-vacuity: `t ↦ exp(t • (−iH))` solves `U' = −iHU`, `U(0) = 1`. -/
theorem exp_propagator (H : Matrix n n ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • ((-Complex.I) • H)))
      ((-Complex.I) • (H * NormedSpace.exp (t • ((-Complex.I) • H)))) t := by
  have := hasDerivAt_exp_smul_const' (𝕂 := ℝ) ((-Complex.I) • H) t
  simpa [smul_mul_assoc] using this

end APEX.Archive.W098b

