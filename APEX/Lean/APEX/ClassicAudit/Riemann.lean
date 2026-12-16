import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Audit of "The First Complete Proof of the Riemann Hypothesis via Spectral Theory
# in a Fractal Hilbert Space" (Preece–Batenin, 2025-03-07, Zenodo 10.5281/zenodo.14993745)

The preprint defines `L f(n) = a n^b + c` with `a = π/φ`, `b = 1/2`, `c = 0`, asserts that `L`
is compact with a self-adjoint (Friedrichs) extension, and asserts
`ζ(1/2 + i t) = 0 ↔ t ∈ spec L`.  The Riemann hypothesis is the Mathlib statement
`RiemannHypothesis`; nothing below proves or disproves it.

Proved here:
* `paper_spectral_claim_false` (main finding): the paper's central equivalence, with spectrum
  `{(π/φ)·√n : n ≥ 1}`, is **false**.  If it held, `t = π/φ` would give a zero `1/2 + i π/φ`;
  by `ζ(conj s) = conj ζ(s)` the point `1/2 - i π/φ` is a zero too, so `-π/φ` would be an
  eigenvalue, but all eigenvalues are positive.  More generally
  `positive_spectrum_forces_no_critical_zeros`: no subset of `(0, ∞)` can be the set of
  zero ordinates on the critical line unless that set is empty.
* `paper_map_not_linear`: read literally, `f ↦ L f` does not depend on `f` and is not linear.
* `not_bounded_of_eigen_sqrt`: read as the multiplication operator `f(n) ↦ a√n f(n)`, it has
  unbounded eigenvalues, so it is not a bounded (a fortiori not a compact) operator.
* `compact_not_selfadjoint`: "compact with discrete spectrum ⇒ self-adjoint" is false: the
  rotation matrix on `ℂ²` (finite rank, hence compact) has the non-real eigenvalue `i` and is
  not Hermitian.
* `critical_line_iff_does_not_give_RH`: an equivalence that only speaks about points
  `1/2 + i t` cannot exclude zeros off the line (abstract logical gap).
* `hilbertPolya_conditional`: the correct Hilbert–Pólya implication: if every nontrivial zero
  is `1/2 + i γ` with `γ` in a set of *real* numbers, then `RiemannHypothesis`.  Constructing
  such a set from an operator is exactly the open problem.
* Known facts, formalized from Mathlib: `zeta_conj_zero`, `zeta_one_sub_zero`,
  `nontrivial_zero_in_strip` (every nontrivial zero has `0 < Re s < 1`).
-/

namespace APEX.ClassicAudit.Riemann

open Complex ComplexConjugate

/-- The eigenvalue sequence of the paper: `λ_n = (π/φ) · √n`. -/
noncomputable def paperEigen (n : ℕ) : ℝ := Real.pi / Real.goldenRatio * Real.sqrt n

lemma paperEigen_pos {n : ℕ} (hn : 1 ≤ n) : 0 < paperEigen n := by
  unfold paperEigen
  have : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have := Real.goldenRatio_pos
  positivity

/-- Zeros of `ζ` are symmetric under complex conjugation. -/
theorem zeta_conj_zero {s : ℂ} (h : riemannZeta s = 0) : riemannZeta (conj s) = 0 := by
  rw [riemannZeta_conj, h, map_zero]

/-- On the critical line: `ζ(1/2 + i t) = 0 → ζ(1/2 - i t) = 0`. -/
theorem critical_zero_neg {t : ℝ} (h : riemannZeta (1 / 2 + t * I) = 0) :
    riemannZeta (1 / 2 + (-t : ℝ) * I) = 0 := by
  have := zeta_conj_zero h
  have e : conj ((1 : ℂ) / 2 + t * I) = 1 / 2 + (-t : ℝ) * I := by
    apply Complex.ext <;> simp
  rwa [e] at this

/-- If the set of zero ordinates on the critical line equals a set of positive reals, then
`ζ` has no zero on the critical line at all. -/
theorem positive_spectrum_forces_no_critical_zeros (S : Set ℝ) (hpos : ∀ t ∈ S, 0 < t)
    (hiff : ∀ t : ℝ, riemannZeta (1 / 2 + t * I) = 0 ↔ t ∈ S) :
    S = ∅ ∧ ∀ t : ℝ, riemannZeta (1 / 2 + t * I) ≠ 0 := by
  have hS : S = ∅ := by
    ext t
    simp only [Set.mem_empty_iff_false, iff_false]
    intro ht
    have h1 := (hiff t).mpr ht
    have h2 := (hiff (-t)).mp (critical_zero_neg h1)
    have := hpos _ h2
    have := hpos _ ht
    linarith
  refine ⟨hS, fun t ht => ?_⟩
  have := (hiff t).mp ht
  rw [hS] at this
  exact this

/-- **Main finding.** The central claim of the preprint,
`ζ(1/2 + i t) = 0 ↔ t ∈ {(π/φ)√n : n ≥ 1}`, is false. -/
theorem paper_spectral_claim_false :
    ¬ ∀ t : ℝ, riemannZeta (1 / 2 + t * I) = 0 ↔ ∃ n : ℕ, 1 ≤ n ∧ t = paperEigen n := by
  intro hiff
  obtain ⟨hS, -⟩ := positive_spectrum_forces_no_critical_zeros
    {t | ∃ n : ℕ, 1 ≤ n ∧ t = paperEigen n}
    (by rintro t ⟨n, hn, rfl⟩; exact paperEigen_pos hn) hiff
  have : paperEigen 1 ∈ {t | ∃ n : ℕ, 1 ≤ n ∧ t = paperEigen n} := ⟨1, le_rfl, rfl⟩
  rw [hS] at this
  exact this

/-- Read literally, `L f (n) = a n^b + c` does not depend on `f`; for `a ≠ 0` it is not
additive (`L 0 ≠ 0`), hence not a linear operator. -/
theorem paper_map_not_linear (a : ℝ) (ha : a ≠ 0) :
    ¬ ∃ T : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ), ∀ f, T f = fun n : ℕ => a * Real.sqrt (n : ℝ) := by
  rintro ⟨T, hT⟩
  have h := congrFun (hT 0) 1
  rw [map_zero] at h
  simp at h
  exact ha h.symm

/-- A bounded linear operator cannot have eigenvectors with eigenvalues `a √n` for all `n`
(`a ≠ 0`): eigenvalues of a bounded operator are bounded by its norm.  Since compact
operators between normed spaces are bounded, the multiplication reading of `L` is not
compact. -/
theorem not_bounded_of_eigen_sqrt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (ha : a ≠ 0) (v : ℕ → E) (hv : ∀ n, v n ≠ 0) :
    ¬ ∃ T : E →L[ℝ] E, ∀ n, T (v n) = (a * Real.sqrt n) • v n := by
  rintro ⟨T, hT⟩
  have key : ∀ n : ℕ, |a| * Real.sqrt n ≤ ‖T‖ := by
    intro n
    have h1 := T.le_opNorm (v n)
    rw [hT, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at h1
    have hpos : 0 < ‖v n‖ := norm_pos_iff.mpr (hv n)
    exact le_of_mul_le_mul_right h1 hpos
  have hapos : 0 < |a| := abs_pos.mpr ha
  obtain ⟨n, hn⟩ := exists_nat_gt ((‖T‖ / |a| + 1) ^ 2)
  have hs : ‖T‖ / |a| + 1 < Real.sqrt n := by
    rw [Real.lt_sqrt (by positivity)]; exact hn
  have := key n
  have h2 : ‖T‖ / |a| * |a| = ‖T‖ := div_mul_cancel₀ _ hapos.ne'
  nlinarith

/-- The rotation matrix `J = !![0, -1; 1, 0]` on `ℂ²`. -/
def J : Matrix (Fin 2) (Fin 2) ℂ := !![0, -1; 1, 0]

/-- "Compact with discrete spectrum ⇒ self-adjoint (real spectrum)" fails already in dimension
2: `J` (finite rank, hence compact) has eigenvalue `i` and is not Hermitian. -/
theorem compact_not_selfadjoint :
    J.mulVec ![1, -I] = I • ![1, -I] ∧ ¬ J.IsHermitian := by
  constructor
  · ext i; fin_cases i <;> simp [J, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro h
    have := congrFun (congrFun h 0) 1
    simp [J, Matrix.conjTranspose_apply] at this
    norm_num at this

/-- Abstract logical gap: an equivalence about points of the critical line never excludes
zeros off the line.  Here `f s = s - 3/4` has its only zero at `3/4` while the equivalence
holds with the empty spectrum. -/
theorem critical_line_iff_does_not_give_RH :
    ∃ (f : ℂ → ℂ) (S : Set ℝ), (∀ t : ℝ, f (1 / 2 + t * I) = 0 ↔ t ∈ S) ∧
      ∃ s, f s = 0 ∧ s.re ≠ 1 / 2 := by
  refine ⟨fun s => s - 3 / 4, ∅, fun t => ?_, 3 / 4, by ring, by norm_num⟩
  simp only [Set.mem_empty_iff_false, iff_false]
  intro h
  have := congrArg Complex.re h
  simp at this
  norm_num at this

/-- **Hilbert–Pólya, correct conditional form.** If every nontrivial zero `s` can be written
as `1/2 + i γ` with `γ` (a complex number) lying in a set of real numbers — for instance the
spectrum of a self-adjoint operator — then the Riemann hypothesis holds.  The hypothesis is
the open part; the preprint does not establish it. -/
theorem hilbertPolya_conditional (S : Set ℂ) (hreal : ∀ γ ∈ S, γ.im = 0)
    (hzeros : ∀ s : ℂ, riemannZeta s = 0 → (¬ ∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 →
      ∃ γ ∈ S, s = 1 / 2 + γ * I) :
    RiemannHypothesis := by
  intro s hs htriv h1
  obtain ⟨γ, hγ, rfl⟩ := hzeros s hs htriv h1
  have := hreal γ hγ
  simp [this]

/-- Functional-equation symmetry of zeros in the open critical strip. -/
theorem zeta_one_sub_zero {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) (hz : riemannZeta s = 0) :
    riemannZeta (1 - s) = 0 := by
  have hs : ∀ n : ℕ, s ≠ -n := by
    intro n hn
    have := congrArg Complex.re hn
    simp at this
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  have hs1 : s ≠ 1 := by
    intro h; rw [h] at h1; simp at h1
  rw [riemannZeta_one_sub hs hs1, hz, mul_zero]

/-- **Classical (Hadamard–de la Vallée Poussin + functional equation).** Every nontrivial zero
of `ζ` lies in the open critical strip `0 < Re s < 1`. -/
theorem nontrivial_zero_in_strip {s : ℂ} (hz : riemannZeta s = 0)
    (htriv : ¬ ∃ n : ℕ, s = -2 * (n + 1)) : 0 < s.re ∧ s.re < 1 := by
  by_contra hcon
  rcases not_and_or.mp hcon with h | h
  · push Not at h
    -- `Re s ≤ 0`; write `s = 1 - w` with `Re w ≥ 1`
    set w := 1 - s with hw
    have hwre : 1 ≤ w.re := by simp [hw]; linarith
    have hsw : s = 1 - w := by simp [hw]
    by_cases hw1 : w = 1
    · have : s = 0 := by rw [hsw, hw1]; ring
      rw [this, riemannZeta_zero] at hz; norm_num at hz
    have hwn : ∀ n : ℕ, w ≠ -n := by
      intro n hn
      have := congrArg Complex.re hn
      simp at this
      have : (0 : ℝ) ≤ n := n.cast_nonneg
      linarith
    have hfe := riemannZeta_one_sub hwn hw1
    rw [← hsw, hz] at hfe
    have hzw : riemannZeta w ≠ 0 := riemannZeta_ne_zero_of_one_le_re hwre
    have hG : Gamma w ≠ 0 := Complex.Gamma_ne_zero hwn
    have h2pi : (2 * (Real.pi : ℂ)) ^ (-w) ≠ 0 := by
      rw [Ne, cpow_eq_zero_iff]; push Not
      intro h; exfalso
      have : (0 : ℝ) < 2 * Real.pi := by positivity
      exact absurd (by exact_mod_cast h : (2 * Real.pi : ℝ) = 0) this.ne'
    have hcos : cos (Real.pi * w / 2) = 0 := by
      have := hfe.symm
      simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at this
      tauto
    obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hcos
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hwk : w = 2 * k + 1 := by
      have h2 : (Real.pi : ℂ) * w = Real.pi * (2 * k + 1) := by linear_combination 2 * hk
      exact mul_left_cancel₀ hpi h2
    -- then `s = -2k`, which is `0` (excluded above) or a trivial zero
    have hsk : s = -2 * k := by rw [hsw, hwk]; ring
    have hre := congrArg Complex.re hwk
    simp at hre
    have hk0 : (0 : ℤ) ≤ k := by
      have : (0 : ℝ) ≤ k := by linarith
      exact_mod_cast this
    rcases (show k = 0 ∨ 1 ≤ k by omega) with h0 | h1'
    · exact hw1 (by rw [hwk, h0]; simp)
    · apply htriv
      refine ⟨(k - 1).toNat, ?_⟩
      rw [hsk]
      have : ((k - 1).toNat : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
      have : (((k - 1).toNat : ℕ) : ℂ) = (k : ℂ) - 1 := by
        rw [← Int.cast_natCast, this]; push_cast; ring
      rw [this]; ring
  · push Not at h
    exact riemannZeta_ne_zero_of_one_le_re h hz

end APEX.ClassicAudit.Riemann
