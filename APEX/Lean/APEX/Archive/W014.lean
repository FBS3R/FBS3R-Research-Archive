import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# FBS3R-W014, claim #4 — refutation (IR divergence of the one-loop example)

Original claim (FBS3R-W014, claim index 4, quoted verbatim as data):
«Однопетлевой пример: ∫d⁴p e^{−2sp²}/(p²)² сходится благодаря гауссову подавлению (Prop. IV.1).»
("One-loop example: ∫ d⁴p e^{−2sp²}/(p²)² converges thanks to Gaussian suppression.")

The Gaussian factor only controls the UV; near `p = 0` the integrand behaves like `1/|p|⁴`,
which in four dimensions is a logarithmic IR divergence.  We prove, for **every** real `s`
(in particular every `s > 0`):

* `not_integrableOn_ball` : the function `p ↦ exp(-2 s ‖p‖²) / ‖p‖⁴` on `ℝ⁴`
  (`EuclideanSpace ℝ (Fin 4)` with Lebesgue measure) is **not** integrable on the unit ball;
* `lintegral_ball_eq_top` : its Lebesgue (lower) integral over the unit ball is `∞`;
* `not_integrable` : consequently it is not integrable on all of `ℝ⁴` either.

Proof: dyadic shells `B(2^{-k}) \ B(2^{-k-1})` each contribute at least
`e^{-2|s|}·(15/16)·vol(B(0,1)) > 0` (using `vol(B r) = r⁴ vol(B 1)`), and there are
infinitely many disjoint shells inside the unit ball.
So the claim as stated is false (the integral diverges); it is DISPROVED.
-/

namespace APEX.Archive.W014

open MeasureTheory Metric ENNReal

local notation "E4" => EuclideanSpace ℝ (Fin 4)

/-- The one-loop integrand `e^{-2 s p²} / (p²)²`. -/
noncomputable def f (s : ℝ) (p : E4) : ℝ := Real.exp (-2 * s * ‖p‖ ^ 2) / ‖p‖ ^ 4

lemma finrank_E4 : Module.finrank ℝ E4 = 4 := finrank_euclideanSpace_fin

/-- Dyadic shell `k`. -/
noncomputable def shell (k : ℕ) : Set E4 := ball 0 ((1/2 : ℝ) ^ k) \ ball 0 ((1/2 : ℝ) ^ (k+1))

lemma measurableSet_shell (k : ℕ) : MeasurableSet (shell k) :=
  measurableSet_ball.diff measurableSet_ball

lemma shell_subset (k : ℕ) : shell k ⊆ ball (0 : E4) 1 := by
  intro p hp
  have h1 : ‖p‖ < (1/2 : ℝ) ^ k := by simpa using hp.1
  have h2 : (1/2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  simpa using lt_of_lt_of_le h1 h2

lemma shell_disjoint : Set.PairwiseDisjoint (Set.univ : Set ℕ) shell := by
  have key : ∀ j k : ℕ, j < k → Disjoint (shell j) (shell k) := by
    intro j k hjk
    refine Set.disjoint_left.2 fun p hpj hpk => hpj.2 ?_
    have h1 : ‖p‖ < (1/2 : ℝ) ^ k := by simpa using hpk.1
    have h2 : (1/2 : ℝ) ^ k ≤ (1/2 : ℝ) ^ (j+1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hjk
    simpa using lt_of_lt_of_le h1 h2
  intro j _ k _ hjk
  rcases lt_or_gt_of_ne hjk with h | h
  · exact key j k h
  · exact (key k j h).symm

lemma f_lower (s : ℝ) (k : ℕ) (p : E4) (hp : p ∈ shell k) :
    Real.exp (-2 * |s|) * 16 ^ k ≤ f s p := by
  have h1 : ‖p‖ < (1/2 : ℝ) ^ k := by simpa using hp.1
  have h2 : (1/2 : ℝ) ^ (k+1) ≤ ‖p‖ := by simpa using hp.2
  have hpos : 0 < ‖p‖ := lt_of_lt_of_le (by positivity) h2
  have hlt1 : ‖p‖ < 1 := by
    have := shell_subset k hp; simpa using this
  have hexp : Real.exp (-2 * |s|) ≤ Real.exp (-2 * s * ‖p‖ ^ 2) := by
    apply Real.exp_le_exp.2
    have hsq : ‖p‖ ^ 2 ≤ 1 := by nlinarith
    have hsq0 : 0 ≤ ‖p‖ ^ 2 := by positivity
    have : s * ‖p‖ ^ 2 ≤ |s| := by
      calc s * ‖p‖ ^ 2 ≤ |s| * ‖p‖ ^ 2 := by
            exact mul_le_mul_of_nonneg_right (le_abs_self s) hsq0
        _ ≤ |s| * 1 := mul_le_mul_of_nonneg_left hsq (abs_nonneg s)
        _ = |s| := mul_one _
    linarith
  have h4 : ‖p‖ ^ 4 * 16 ^ k ≤ 1 := by
    have : ‖p‖ ^ 4 ≤ ((1/2 : ℝ) ^ k) ^ 4 := pow_le_pow_left₀ hpos.le h1.le 4
    calc ‖p‖ ^ 4 * 16 ^ k ≤ ((1/2 : ℝ) ^ k) ^ 4 * 16 ^ k := by gcongr
      _ = 1 := by rw [← pow_mul, mul_comm k 4, pow_mul, ← mul_pow]; norm_num
  have hp4 : 0 < ‖p‖ ^ 4 := by positivity
  unfold f
  rw [le_div_iff₀ hp4]
  calc Real.exp (-2 * |s|) * 16 ^ k * ‖p‖ ^ 4
      = Real.exp (-2 * |s|) * (‖p‖ ^ 4 * 16 ^ k) := by ring
    _ ≤ Real.exp (-2 * |s|) * 1 := by gcongr
    _ ≤ Real.exp (-2 * s * ‖p‖ ^ 2) := by rw [mul_one]; exact hexp

lemma volume_ball_E4 (r : ℝ) (hr : 0 ≤ r) :
    volume (ball (0 : E4) r) = ENNReal.ofReal (r ^ 4) * volume (ball (0 : E4) 1) := by
  rw [Measure.addHaar_ball volume (0 : E4) hr, finrank_E4]

/-- Each dyadic shell contributes at least a fixed positive amount. -/
lemma shell_contrib (s : ℝ) (k : ℕ) :
    ENNReal.ofReal (Real.exp (-2 * |s|) * (15/16)) * volume (ball (0 : E4) 1)
      ≤ ∫⁻ p in shell k, ‖f s p‖ₑ := by
  set V := volume (ball (0 : E4) 1)
  have hV : V ≠ ∞ := measure_ball_lt_top.ne
  set c := Real.exp (-2 * |s|)
  have hc : 0 < c := Real.exp_pos _
  -- pointwise lower bound
  have hpt : ∀ p ∈ shell k, ENNReal.ofReal (c * 16 ^ k) ≤ ‖f s p‖ₑ := by
    intro p hp
    have hf0 : 0 ≤ f s p := le_trans (by positivity) (f_lower s k p hp)
    rw [Real.eNorm_eq_ofReal hf0]
    exact ENNReal.ofReal_le_ofReal (f_lower s k p hp)
  have hint := setLIntegral_mono' (μ := volume) (measurableSet_shell k) hpt
  rw [setLIntegral_const] at hint
  refine le_trans ?_ hint
  -- measure of the shell
  have hmeas : volume (ball (0 : E4) ((1/2 : ℝ) ^ k)) - volume (ball (0 : E4) ((1/2 : ℝ) ^ (k+1)))
      ≤ volume (shell k) := le_measure_sdiff
  have hab : ((1/2 : ℝ) ^ (k+1)) ^ 4 ≤ ((1/2 : ℝ) ^ k) ^ 4 := by
    apply pow_le_pow_left₀ (by positivity)
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)
  rw [volume_ball_E4 ((1/2 : ℝ) ^ k) (by positivity),
    volume_ball_E4 ((1/2 : ℝ) ^ (k+1)) (by positivity),
    ← ENNReal.sub_mul (fun _ _ => hV), ← ENNReal.ofReal_sub _ (by positivity)] at hmeas
  calc ENNReal.ofReal (c * (15/16)) * V
      = ENNReal.ofReal (c * 16 ^ k) *
          (ENNReal.ofReal (((1/2 : ℝ) ^ k) ^ 4 - ((1/2 : ℝ) ^ (k+1)) ^ 4) * V) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [← pow_mul, ← pow_mul, mul_comm k 4, mul_comm (k+1) 4, pow_mul, pow_mul, pow_succ]
        have : (16 : ℝ) ^ k * ((1/2) ^ 4) ^ k = 1 := by rw [← mul_pow]; norm_num
        linear_combination (-(15/16 : ℝ) * c) * this
    _ ≤ ENNReal.ofReal (c * 16 ^ k) * volume (shell k) := by gcongr

/-- The Lebesgue integral of the one-loop integrand over the unit ball of `ℝ⁴` is `+∞`. -/
theorem lintegral_ball_eq_top (s : ℝ) :
    ∫⁻ p in ball (0 : E4) 1, ‖f s p‖ₑ = ∞ := by
  set κ := ENNReal.ofReal (Real.exp (-2 * |s|) * (15/16)) * volume (ball (0 : E4) 1)
  have hκ : κ ≠ 0 := by
    refine mul_ne_zero ?_ (measure_ball_pos volume (0 : E4) one_pos).ne'
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hN : ∀ N : ℕ, (N : ℝ≥0∞) * κ ≤ ∫⁻ p in ball (0 : E4) 1, ‖f s p‖ₑ := by
    intro N
    have hsub : (⋃ k ∈ Finset.range N, shell k) ⊆ ball (0 : E4) 1 :=
      Set.iUnion₂_subset fun k _ => shell_subset k
    calc (N : ℝ≥0∞) * κ = ∑ _k ∈ Finset.range N, κ := by simp
      _ ≤ ∑ k ∈ Finset.range N, ∫⁻ p in shell k, ‖f s p‖ₑ :=
          Finset.sum_le_sum fun k _ => shell_contrib s k
      _ = ∫⁻ p in ⋃ k ∈ Finset.range N, shell k, ‖f s p‖ₑ :=
          (lintegral_biUnion_finset (shell_disjoint.subset (Set.subset_univ _))
            (fun k _ => measurableSet_shell k) _).symm
      _ ≤ ∫⁻ p in ball (0 : E4) 1, ‖f s p‖ₑ := lintegral_mono_set hsub
  by_contra hne
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt hκ hne
  exact absurd (hN n) (not_le.2 hn)

/-- **W014 #4 is false**: `e^{-2 s p²}/(p²)²` is not integrable on the unit ball of `ℝ⁴`,
for any real `s` (Gaussian suppression does not cure the IR divergence at `p = 0`). -/
theorem not_integrableOn_ball (s : ℝ) :
    ¬ IntegrableOn (f s) (ball (0 : E4) 1) := by
  intro h
  have h2 := h.2
  rw [hasFiniteIntegral_def, lintegral_ball_eq_top s] at h2
  exact lt_irrefl _ h2

/-- Hence the one-loop integral over all of `ℝ⁴` diverges too. -/
theorem not_integrable (s : ℝ) : ¬ Integrable (f s) (volume : Measure E4) :=
  fun h => not_integrableOn_ball s h.integrableOn

end APEX.Archive.W014

