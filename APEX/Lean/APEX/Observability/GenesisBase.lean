import Mathlib
import APEX.Cosmology.LensSpectrum2

open scoped BigOperators
namespace APEXObservabilityContracts

-- Exact contracts, independent of proof tactic choices.
def NoiseObstruction : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) (ε : ℝ), ‖x - y‖ ≤ 2 * ε →
    ∃ z : E, ‖z - x‖ ≤ ε ∧ ‖z - y‖ ≤ ε

def NearestPrediction : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] (x y z : E) (ε δ : ℝ),
    δ ≤ ‖x - y‖ → ‖z - x‖ ≤ ε → 2 * ε < δ → ‖z - x‖ < ‖z - y‖

def conv {F : Type} [Field F] (a b : ℕ → F) (n : ℕ) : F :=
  ∑ i ∈ Finset.range (n + 1), a i * b (n - i)

def cutoff {F : Type} [Field F] (a : ℕ → F) (b : ℕ) : Prop :=
  ∀ n > b, a n = 0

-- Formal power series represented by coefficient sequences, without any convergence assumption.
def PrefixCertificate : Prop :=
  ∀ (F : Type) [Field F] (f₁ f₂ d₁ d₂ p₁ p₂ : ℕ → F) (b₁ b₂ e₁ e₂ : ℕ),
    d₁ 0 = 1 → d₂ 0 = 1 → cutoff p₁ b₁ → cutoff p₂ b₂ →
    cutoff d₁ e₁ → cutoff d₂ e₂ →
    (∀ n, conv d₁ f₁ n = p₁ n) → (∀ n, conv d₂ f₂ n = p₂ n) →
    (∀ n ≤ max (b₁ + e₂) (b₂ + e₁), f₁ n = f₂ n) → f₁ = f₂

def CommonDenominator : Prop :=
  ∀ (F : Type) [Field F] (f₁ f₂ d p₁ p₂ : ℕ → F) (b₁ b₂ : ℕ),
    d 0 = 1 → cutoff p₁ b₁ → cutoff p₂ b₂ →
    (∀ n, conv d f₁ n = p₁ n) → (∀ n, conv d f₂ n = p₂ n) →
    (∀ n ≤ max b₁ b₂, f₁ n = f₂ n) → f₁ = f₂

def eigenvalue (k : ℕ) : ℝ := (k : ℝ) * ((k : ℝ) + 2)
noncomputable def heatTerm (d : ℕ → ℤ) (t : ℝ) (k : ℕ) : ℝ :=
  (d k : ℝ) * Real.exp (-t * eigenvalue k)
noncomputable def heat (d : ℕ → ℤ) (t : ℝ) : ℝ := ∑' k : ℕ, heatTerm d t k
noncomputable def ratio (K : ℕ) (t : ℝ) : ℝ := Real.exp (-2 * t * ((K : ℝ) + 1))
noncomputable def upper (K : ℕ) (t : ℝ) : ℝ :=
  ((K : ℝ) + 1)^2 * Real.exp (-t * eigenvalue K) *
    (1 + ratio K t) / (1 - ratio K t)^3

def MultiplicityBound (d : ℕ → ℤ) : Prop := ∀ k, |(d k : ℝ)| ≤ ((k : ℝ) + 1)^2

def HeatUpper : Prop :=
  ∀ (d : ℕ → ℤ) (K : ℕ) (t : ℝ), 0 < t → MultiplicityBound d →
    (∀ k < K, d k = 0) → Summable (heatTerm d t) ∧ |heat d t| ≤ upper K t

def HeatLower : Prop :=
  ∀ (d : ℕ → ℤ) (K : ℕ) (t : ℝ), 1 ≤ K → 0 < t → MultiplicityBound d →
    (∀ k < K, d k = 0) → d K ≠ 0 →
    Real.log (16 * ((K : ℝ) + 1)^2) / (2 * ((K : ℝ) + 1)) ≤ t →
    Summable (heatTerm d t) ∧ Real.exp (-t * eigenvalue K) / 2 ≤ |heat d t|

-- R = compression, J = its isometric adjoint/right inverse in the paper.
-- Contractivity of I - J R is explicit; it holds for orthogonal compression.
def Compression : Prop :=
  ∀ (V W : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (R : V →L[ℝ] W) (J : W →L[ℝ] V) (A : V →L[ℝ] V),
    R.comp J = ContinuousLinearMap.id ℝ W →
    ‖ContinuousLinearMap.id ℝ V - J.comp R‖ ≤ 1 →
    (∀ B : W →L[ℝ] W, ‖(R.comp A).comp (ContinuousLinearMap.id ℝ V - J.comp R)‖ ≤
      ‖R.comp A - B.comp R‖) ∧
    ‖R.comp A - ((R.comp A).comp J).comp R‖ =
      ‖(R.comp A).comp (ContinuousLinearMap.id ℝ V - J.comp R)‖

open APEX.Cosmology.LensSpectrum in
def lensDifference (m : ℕ) (k : ℕ) : ℤ :=
  (lensMult (4*m) 3 k : ℤ) - (lensMult (4*m) (2*(m : ℤ)-1) k : ℤ)

-- Explicit asymptotic inequality (uniform for t ≥ t₀); no Big-O API required.
def LensFamilyDecay : Prop :=
  ∀ (t₀ : ℝ), 0 < t₀ → ∃ C : ℝ, 0 < C ∧
    ∀ (m : ℕ), 4 ≤ m → ¬ 3 ∣ m → ∀ t ≥ t₀,
      Summable (heatTerm (lensDifference m) t) ∧
      |heat (lensDifference m) t| ≤ C * (4 * (m : ℝ))^2 *
        Real.exp (-t₀ * (4 * (m : ℝ))^2 / 9)

-- Full Hilbert-space bridge for the paper's orthogonal compression.
def HilbertProjection : Prop :=
  ∀ (V W : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (R : V →L[ℝ] W), R.comp R.adjoint = ContinuousLinearMap.id ℝ W →
    ‖ContinuousLinearMap.id ℝ V - R.adjoint.comp R‖ ≤ 1

open APEX.Cosmology.LensSpectrum in
def LensFamilyBlindness : Prop :=
  ∀ (t₀ ε : ℝ) (M : ℕ), 0 < t₀ → 0 < ε →
    ∃ m : ℕ, M ≤ m ∧ 4 ≤ m ∧ ¬ 3 ∣ m ∧
      ¬ LensEquiv (4*m) 3 (2*(m : ℤ)-1) ∧
      (∀ k < 2*(2*m/3)+2, lensDifference m k = 0) ∧
      lensDifference m (2*(2*m/3)+2) ≠ 0 ∧
      (∀ t ≥ t₀, Summable (heatTerm (lensDifference m) t) ∧ |heat (lensDifference m) t| ≤ 2*ε)

end APEXObservabilityContracts


namespace APEXObservabilityProofs
open APEXObservabilityContracts

-- A finite-sum certificate for a quadratic geometric majorant.
private theorem obs_quad_geom_partial (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1)
    (n : ℕ) :
    (∑ j ∈ Finset.range n, ((j : ℝ) + 1)^2 * r^j) ≤
      (1 + r) / (1 - r)^3 := by
  let P : ℝ → ℝ := fun x => (x+1)^2*(1-r)^2 + 2*(x+1)*r*(1-r) + r*(1+r)
  let T : ℕ → ℝ := fun j => r^j * P (j : ℝ) / (1-r)^3
  have hd : 0 < 1-r := sub_pos.mpr hr1
  have hT : ∀ j, 0 ≤ T j := by
    intro j
    dsimp [T, P]
    positivity
  have hs : ∀ j : ℕ, T j - T (j+1) = ((j : ℝ)+1)^2*r^j := by
    intro j
    have hp : P (j : ℝ) - r * P ((j : ℝ)+1) = ((j : ℝ)+1)^2*(1-r)^3 := by
      dsimp [P]
      ring
    change r^j * P (j : ℝ) / (1-r)^3 - r^(j+1) * P ((j+1 : ℕ) : ℝ) / (1-r)^3 = _
    rw [pow_succ, Nat.cast_add, Nat.cast_one, ← sub_div]
    calc
      (r^j * P (j : ℝ) - r^j*r * P ((j : ℝ)+1)) / (1-r)^3 =
          r^j * (P (j : ℝ) - r*P ((j : ℝ)+1)) / (1-r)^3 := by ring
      _ = ((j : ℝ)+1)^2*r^j := by
        rw [hp]
        field_simp [ne_of_gt hd]
  have htel : ∀ l : ℕ, (∑ j ∈ Finset.range l, ((j : ℝ)+1)^2*r^j) + T l = T 0 := by
    intro l
    induction l with
    | zero => simp
    | succ l ih =>
      rw [Finset.sum_range_succ]
      linarith [hs l]
  have hz : T 0 = (1+r)/(1-r)^3 := by
    dsimp [T, P]
    field_simp [ne_of_gt hd]
    ring
  linarith [htel n, hT n]

private theorem obs_heat_point (d : ℕ → ℤ) (K : ℕ) (t : ℝ)
    (ht : 0 < t) (hd : MultiplicityBound d) (j : ℕ) :
    ‖heatTerm d t (j+K)‖ ≤
      (((K : ℝ)+1)^2 * Real.exp (-t * eigenvalue K)) *
        (((j : ℝ)+1)^2 * (ratio K t)^j) := by
  have hK : 0 ≤ (K : ℝ) := Nat.cast_nonneg K
  have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg j
  have hlin : (j : ℝ)+(K : ℝ)+1 ≤ ((K : ℝ)+1)*((j : ℝ)+1) := by
    nlinarith [mul_nonneg hK hj]
  have hsq : (((j+K : ℕ) : ℝ)+1)^2 ≤ ((K : ℝ)+1)^2*((j : ℝ)+1)^2 := by
    rw [Nat.cast_add, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hlin 2
  have hEig : eigenvalue K + 2*((K : ℝ)+1)*(j : ℝ) ≤ eigenvalue (j+K) := by
    unfold eigenvalue
    rw [Nat.cast_add]
    nlinarith [sq_nonneg (j : ℝ)]
  have he : Real.exp (-t * eigenvalue (j+K)) ≤
      Real.exp (-t * eigenvalue K) * (ratio K t)^j := by
    have harg : -t * eigenvalue (j+K) ≤ -t * eigenvalue K + (j : ℝ)*(-2*t*((K : ℝ)+1)) := by
      calc
        -t * eigenvalue (j+K) ≤ -t * (eigenvalue K + 2*((K : ℝ)+1)*(j : ℝ)) :=
          mul_le_mul_of_nonpos_left hEig (by linarith)
        _ = _ := by ring
    calc
      _ ≤ Real.exp (-t * eigenvalue K + (j : ℝ)*(-2*t*((K : ℝ)+1))) := Real.exp_le_exp.mpr harg
      _ = _ := by rw [Real.exp_add, Real.exp_nat_mul, ratio]
  have hb : |(d (j+K) : ℝ)| ≤ ((K : ℝ)+1)^2*((j : ℝ)+1)^2 := by
    calc
      |(d (j+K) : ℝ)| ≤ (((j+K : ℕ) : ℝ)+1)^2 := hd (j+K)
      _ ≤ ((K : ℝ)+1)^2*((j : ℝ)+1)^2 := hsq
  rw [Real.norm_eq_abs, heatTerm, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ (((K : ℝ)+1)^2*((j : ℝ)+1)^2) *
        (Real.exp (-t * eigenvalue K) * (ratio K t)^j) :=
      mul_le_mul hb he (le_of_lt (Real.exp_pos _)) (by positivity)
    _ = _ := by ring

theorem heat_upper : APEXObservabilityContracts.HeatUpper := by
  intro d K t ht hd hz
  let r : ℝ := ratio K t
  let A : ℝ := ((K : ℝ)+1)^2 * Real.exp (-t*eigenvalue K)
  let f : ℕ → ℝ := fun j => ‖heatTerm d t (j+K)‖
  have hr : 0 ≤ r := by dsimp [r, ratio]; positivity
  have hr1 : r < 1 := by
    dsimp [r, ratio]
    apply Real.exp_lt_one_iff.mpr
    have hpos : 0 < 2*t*((K : ℝ)+1) := by positivity
    linarith
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hf : ∀ j, 0 ≤ f j := fun j => norm_nonneg (heatTerm d t (j+K))
  have hpoint : ∀ j, f j ≤ A * (((j : ℝ)+1)^2*r^j) :=
    obs_heat_point d K t ht hd
  have hsum : ∀ n : ℕ, (∑ j ∈ Finset.range n, f j) ≤ A*((1+r)/(1-r)^3) := by
    intro n
    calc
      _ ≤ ∑ j ∈ Finset.range n, A * (((j : ℝ)+1)^2*r^j) :=
        Finset.sum_le_sum (fun j _ => hpoint j)
      _ = A * (∑ j ∈ Finset.range n, ((j : ℝ)+1)^2*r^j) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (obs_quad_geom_partial r hr hr1 n) hA
  have htail : Summable f := summable_of_sum_range_le hf hsum
  have hbound : (∑' j, f j) ≤ A*((1+r)/(1-r)^3) :=
    Real.tsum_le_of_sum_range_le hf hsum
  have hnorm : Summable (fun k : ℕ => ‖heatTerm d t k‖) :=
    (summable_nat_add_iff K).mp htail
  have hfull : Summable (heatTerm d t) := hnorm.of_norm
  refine ⟨hfull, ?_⟩
  have hzero : (∑ k ∈ Finset.range K, ‖heatTerm d t k‖) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    simp [heatTerm, hz k (Finset.mem_range.mp hk)]
  have heq : (∑' k : ℕ, ‖heatTerm d t k‖) = ∑' j, f j := by
    have h := hnorm.sum_add_tsum_nat_add K
    rw [hzero, zero_add] at h
    exact h.symm
  calc
    |heat d t| = ‖∑' k : ℕ, heatTerm d t k‖ := by rw [heat, Real.norm_eq_abs]
    _ ≤ ∑' k : ℕ, ‖heatTerm d t k‖ := norm_tsum_le_tsum_norm hnorm
    _ = ∑' j, f j := heq
    _ ≤ A*((1+r)/(1-r)^3) := hbound
    _ = upper K t := by dsimp [A, r, upper]; ring

end APEXObservabilityProofs

namespace APEXObservabilityProofs
open APEXObservabilityContracts
open APEX.Cosmology.LensSpectrum
open Filter

private theorem lensMult_bound (p : ℕ) (q : ℤ) (k : ℕ) :
    lensMult p q k ≤ (k+1)^2 := by
  unfold lensMult lensSet
  calc
    _ ≤ (Finset.range (k+1) ×ˢ Finset.range (k+1)).card := by
      apply Finset.card_le_card
      intro x hx
      exact (Finset.mem_filter.mp hx).1
    _ = (k+1)^2 := by simp [pow_two]

private theorem lensDifference_bound (m k : ℕ) :
    |((lensDifference m k : ℤ) : ℝ)| ≤ ((k : ℝ)+1)^2 := by
  unfold lensDifference
  push_cast
  have ha : 0 ≤ (lensMult (4*m) 3 k : ℝ) := Nat.cast_nonneg _
  have hb : 0 ≤ (lensMult (4*m) (2*(m:ℤ)-1) k : ℝ) := Nat.cast_nonneg _
  have h1 : (lensMult (4*m) 3 k : ℝ) ≤ ((k:ℝ)+1)^2 := by
    exact_mod_cast lensMult_bound _ _ _
  have h2 : (lensMult (4*m) (2*(m:ℤ)-1) k : ℝ) ≤ ((k:ℝ)+1)^2 := by
    exact_mod_cast lensMult_bound _ _ _
  rw [abs_le]
  constructor <;> linarith

private theorem lens_mult_zero_below (m k : ℕ) (hm : 4 ≤ m) (h3 : ¬ 3 ∣ m) (hk : k < 2*(2*m/3)+2) :
    lensDifference m k = 0 := by
  unfold lensDifference
  have h := APEX.Cosmology.LensSpectrum2.lens_family_sharp m hm h3
  have heq := h.2.2.2.1 k hk
  simp [heq]

theorem lens_decay : APEXObservabilityContracts.LensFamilyDecay := by
  intro t₀ ht₀
  let C : ℝ := 2 / (1 - Real.exp (-2*t₀))^3
  refine ⟨C, ?_, ?_⟩
  · dsimp [C]
    have he : Real.exp (-2*t₀) < 1 := by
      apply Real.exp_lt_one_iff.mpr
      linarith
    positivity
  · intro m hm h3 t ht
    have hmult : MultiplicityBound (lensDifference m) := lensDifference_bound m
    let N : ℕ := 2*(2*m/3)+2
    have hzero : ∀ k < N, lensDifference m k = 0 := by
      intro k hk
      exact lens_mult_zero_below m k hm h3 (by simpa [N] using hk)
    have hpos : 0 < t := lt_of_lt_of_le ht₀ ht
    have hu := heat_upper (lensDifference m) N t hpos hmult hzero
    refine ⟨hu.1, ?_⟩
    have hmR : 4 ≤ (m : ℝ) := by exact_mod_cast hm
    have hNlo : (4 * (m : ℝ)) / 3 ≤ (N : ℝ) + 1 := by
      dsimp [N]
      have hnat : 4*m ≤ 3*(N+1) := by dsimp [N]; omega
      have hcast : (4*(m:ℝ)) ≤ 3*((N:ℝ)+1) := by exact_mod_cast hnat
      nlinarith
    have hNhi : (N : ℝ) + 1 ≤ 4 * (m : ℝ) := by
      dsimp [N]
      have hnat : 2*(2*m/3)+3 ≤ 4*m := by omega
      exact_mod_cast hnat
    have hratio : ratio N t ≤ Real.exp (-2*t₀) := by
      dsimp [ratio]
      apply Real.exp_le_exp.mpr
      have hNk : 0 ≤ (N : ℝ) + 1 := by positivity
      nlinarith [mul_nonneg (le_of_lt ht₀) hNk]
    have hden : 1 - ratio N t ≥ 1 - Real.exp (-2*t₀) := by linarith
    have hdenpos : 0 < 1 - Real.exp (-2*t₀) := by
      have he : Real.exp (-2*t₀) < 1 := by
        apply Real.exp_lt_one_iff.mpr
        linarith
      linarith
    have hnum : 1 + ratio N t ≤ 2 := by
      have hr : ratio N t < 1 := by
        dsimp [ratio]
        apply Real.exp_lt_one_iff.mpr
        have hNk : 0 < (N : ℝ) + 1 := by positivity
        nlinarith [mul_pos hpos hNk]
      linarith
    have hsq : ((N : ℝ)+1)^2 ≤ (4*(m:ℝ))^2 := by
      nlinarith [sq_nonneg ((N:ℝ)+1), sq_nonneg (4*(m:ℝ))]
    have hexp : Real.exp (-t * eigenvalue N) ≤
        Real.exp (-t₀ * (4*(m:ℝ))^2 / 9) := by
      apply Real.exp_le_exp.mpr
      unfold eigenvalue
      have htpos : 0 ≤ t := le_of_lt hpos
      have hquad : ((4*(m:ℝ))/3)^2 = (4*(m:ℝ))^2/9 := by ring
      have hsqlo : (4*(m:ℝ)/3)^2 ≤ ((N:ℝ)+1)^2 := by
        nlinarith [sq_nonneg ((N:ℝ)+1 - 4*(m:ℝ)/3)]
      have hnatStrong : 4*m+3 ≤ 3*(N+1) := by dsimp [N]; omega
      have hstrong : 4*(m:ℝ)/3 + 1 ≤ (N:ℝ)+1 := by
        have hcast : (4*(m:ℝ)+3) ≤ 3*((N:ℝ)+1) := by exact_mod_cast hnatStrong
        nlinarith
      have hEiglo : (4*(m:ℝ))^2/9 ≤ eigenvalue N := by
        unfold eigenvalue
        rw [← hquad]
        nlinarith [sq_nonneg (4*(m:ℝ)/3), hstrong, hmR]
      have hthreshold : 0 ≤ (4*(m:ℝ))^2/9 := by positivity
      have hprod : t₀*((4*(m:ℝ))^2/9) ≤ t*eigenvalue N := by
        calc
          t₀*((4*(m:ℝ))^2/9) ≤ t*((4*(m:ℝ))^2/9) :=
            mul_le_mul_of_nonneg_right ht hthreshold
          _ ≤ t*eigenvalue N := mul_le_mul_of_nonneg_left hEiglo (le_of_lt hpos)
      have hprod' : t₀*(4*(m:ℝ))^2/9 ≤ t*eigenvalue N := by
        convert hprod using 1
        ring
      simpa [eigenvalue] using (show -t*eigenvalue N ≤ -t₀*(4*(m:ℝ))^2/9 by linarith [hprod'])
    have hupper : upper N t ≤ C * (4*(m:ℝ))^2 *
        Real.exp (-t₀*(4*(m:ℝ))^2/9) := by
      unfold upper
      dsimp [C]
      have hratio_nonneg : 0 ≤ ratio N t := by dsimp [ratio]; positivity
      have hdenpow : (1-Real.exp (-2*t₀))^3 ≤ (1-ratio N t)^3 :=
        pow_le_pow_left₀ (by linarith) hden 3
      have hbasepos : 0 < 1-ratio N t := lt_of_lt_of_le hdenpos hden
      have hfrac : (1+ratio N t)/(1-ratio N t)^3 ≤
          2/(1-Real.exp (-2*t₀))^3 := by
        have hdenp : 0 < (1-Real.exp (-2*t₀))^3 := by positivity
        have hdenq : 0 < (1-ratio N t)^3 := by positivity
        calc
          (1+ratio N t)/(1-ratio N t)^3 ≤ 2/(1-ratio N t)^3 :=
            div_le_div_of_nonneg_right hnum (le_of_lt hdenq)
          _ ≤ 2/(1-Real.exp (-2*t₀))^3 := by
            apply (div_le_div_iff₀ hdenq hdenp).2
            nlinarith [hdenpow]
      have hposExp := Real.exp_pos (-t*eigenvalue N)
      have hprod : ((N:ℝ)+1)^2 * Real.exp (-t*eigenvalue N) ≤
          (4*(m:ℝ))^2 * Real.exp (-t₀*(4*(m:ℝ))^2/9) := by
        calc
          ((N:ℝ)+1)^2 * Real.exp (-t*eigenvalue N) ≤
              (4*(m:ℝ))^2 * Real.exp (-t*eigenvalue N) :=
            mul_le_mul_of_nonneg_right hsq (le_of_lt hposExp)
          _ ≤ (4*(m:ℝ))^2 * Real.exp (-t₀*(4*(m:ℝ))^2/9) :=
            mul_le_mul_of_nonneg_left hexp (by positivity)
      have hfac : (1+ratio N t)/(1-ratio N t)^3 ≤ C := by
        dsimp [C]
        exact hfrac
      calc
        ((N:ℝ)+1)^2 * Real.exp (-t*eigenvalue N) *
            (1+ratio N t)/(1-ratio N t)^3
          ≤ (4*(m:ℝ))^2 * Real.exp (-t₀*(4*(m:ℝ))^2/9) * C := by
              calc
                _ ≤ (4*(m:ℝ))^2 * Real.exp (-t₀*(4*(m:ℝ))^2/9) *
                    ((1+ratio N t)/(1-ratio N t)^3) := by
                  have heq : ((N:ℝ)+1)^2 * Real.exp (-t*eigenvalue N) *
                      (1+ratio N t)/(1-ratio N t)^3 =
                      (((N:ℝ)+1)^2 * Real.exp (-t*eigenvalue N)) *
                        ((1+ratio N t)/(1-ratio N t)^3) := by
                    field_simp [ne_of_gt hbasepos]
                  rw [heq]
                  exact mul_le_mul_of_nonneg_right hprod (by positivity)
                _ ≤ _ := mul_le_mul_of_nonneg_left hfac (by positivity)
        _ = C * (4*(m:ℝ))^2 * Real.exp (-t₀*(4*(m:ℝ))^2/9) := by ring
    exact le_trans hu.2 hupper

end APEXObservabilityProofs

namespace APEXObservabilityProofs
open APEXObservabilityContracts
open APEX.Cosmology.LensSpectrum
open Filter

theorem lens_blindness : APEXObservabilityContracts.LensFamilyBlindness := by
  intro t₀ ε M ht₀ hε
  obtain ⟨C, hCpos, hdecay⟩ := lens_decay t₀ ht₀
  let mseq : ℕ → ℕ := fun n => 3*n+1
  let z : ℕ → ℝ := fun n => t₀ * (4*(mseq n : ℝ))^2 / 9
  have hmseq : Filter.Tendsto (fun n : ℕ => (mseq n : ℝ)) atTop atTop := by
    apply Filter.tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ))
      (g := fun n : ℕ => (mseq n : ℝ))
    · intro n
      dsimp [mseq]
      exact_mod_cast (show n ≤ 3*n+1 by omega)
    · exact tendsto_natCast_atTop_atTop
  have hzsq : Filter.Tendsto (fun n : ℕ => (mseq n : ℝ)^2) atTop atTop := by
    simpa [pow_two] using hmseq.atTop_mul_atTop₀ hmseq
  have hz : Filter.Tendsto z atTop atTop := by
    have hc : 0 < t₀*16/9 := by positivity
    have heq : z = fun n => (mseq n : ℝ)^2 * (t₀*16/9) := by
      funext n
      dsimp [z]
      ring
    rw [heq]
    exact hzsq.atTop_mul_const hc
  have hsmall : Filter.Tendsto (fun n : ℕ => C * (4*(mseq n : ℝ))^2 * Real.exp (-z n)) atTop (nhds 0) := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hz
    have h' := h.const_mul (9*C/t₀)
    have heq : (fun n : ℕ => C * (4*(mseq n : ℝ))^2 * Real.exp (-z n)) =ᶠ[atTop]
        (fun n => (9*C/t₀) * (z n * Real.exp (-z n))) := by
      filter_upwards with n
      dsimp [z]
      field_simp [ne_of_gt ht₀]
    have hNorm : Filter.Tendsto
        (fun n : ℕ => (9*C/t₀) * (z n * Real.exp (-z n))) atTop (nhds 0) := by
      simpa [Function.comp_def, pow_one] using h'
    exact hNorm.congr' heq.symm
  have hEventually := hsmall.eventually (Iio_mem_nhds (by linarith : 0 < 2*ε))
  let n₀ : ℕ := max M 4
  have hlarge : ∀ᶠ n : ℕ in atTop, n₀ ≤ n := eventually_ge_atTop n₀
  obtain ⟨n, hnsmall, hnlarge⟩ := (hEventually.and hlarge).exists
  let m : ℕ := mseq n
  have hmM : M ≤ m := by dsimp [m, mseq] at *; omega
  have hm4 : 4 ≤ m := by dsimp [m, mseq] at *; omega
  have h3 : ¬ 3 ∣ m := by
    dsimp [m, mseq]
    intro hd
    obtain ⟨q, hq⟩ := hd
    omega
  have hsharp := APEX.Cosmology.LensSpectrum2.lens_family_sharp m hm4 h3
  rcases hsharp with ⟨_, _, hne, heq, hneq⟩
  refine ⟨m, hmM, hm4, h3, hne, ?_, ?_, ?_⟩
  · intro k hk
    exact lens_mult_zero_below m k hm4 h3 hk
  · unfold lensDifference
    exact sub_ne_zero.mpr (by exact_mod_cast hneq)
  · intro t ht
    have hb := hdecay m hm4 h3 t ht
    refine ⟨hb.1, ?_⟩
    have hsmall' : C * (4*(m:ℝ))^2 * Real.exp (-t₀*(4*(m:ℝ))^2/9) < 2*ε := by
      have heq : -(t₀ * (4 * (mseq n : ℝ))^2 / 9) =
          -(t₀ * (4 * (mseq n : ℝ))^2) / 9 := by ring
      simpa [m, z, heq] using hnsmall
    exact le_trans hb.2 (le_of_lt hsmall')

end APEXObservabilityProofs

namespace APEXObservabilityProofs

theorem common_denominator : APEXObservabilityContracts.CommonDenominator := by
  intro F inst f₁ f₂ d p₁ p₂ b₁ b₂ hd hp₁ hp₂ hc₁ hc₂ hprefix
  have hAll : ∀ n, f₁ n = f₂ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hn : n ≤ max b₁ b₂
      · exact hprefix n hn
      · have hlt : max b₁ b₂ < n := Nat.lt_of_not_ge hn
        have hconv : APEXObservabilityContracts.conv d (fun j => f₁ j - f₂ j) n = 0 := by
          calc
            APEXObservabilityContracts.conv d (fun j => f₁ j - f₂ j) n =
                APEXObservabilityContracts.conv d f₁ n - APEXObservabilityContracts.conv d f₂ n := by
                  simp [APEXObservabilityContracts.conv, Finset.sum_sub_distrib, mul_sub]
            _ = p₁ n - p₂ n := by rw [hc₁ n, hc₂ n]
            _ = 0 := by
              have hn₁ : b₁ < n := lt_of_le_of_lt (le_max_left b₁ b₂) hlt
              have hn₂ : b₂ < n := lt_of_le_of_lt (le_max_right b₁ b₂) hlt
              simp [hp₁ n hn₁, hp₂ n hn₂]
        have hsum : ∑ i ∈ Finset.range (n + 1), d i * (f₁ (n - i) - f₂ (n - i)) = 0 := hconv
        rw [Finset.sum_eq_single 0] at hsum
        ·
          have hdiff : f₁ n - f₂ n = 0 := by simpa [hd] using hsum
          exact sub_eq_zero.mp hdiff
        · intro i hi hne
          have hiPos : 0 < i := Nat.pos_of_ne_zero hne
          have hiLe : i ≤ n := by simpa using Finset.mem_range.mp hi
          have hij : n - i < n := by omega
          have hEq := ih (n - i) hij
          simp [hEq]
        · simp
  funext n
  exact hAll n

end APEXObservabilityProofs

namespace APEXObservabilityProofs
open APEXObservabilityContracts

theorem «prefix» : PrefixCertificate := by
  intro F inst f₁ f₂ d₁ d₂ p₁ p₂ b₁ b₂ e₁ e₂ hd₁ hd₂ hp₁ hp₂ he₁ he₂ hf₁ hf₂ hprefix
  have hmk (a b : ℕ → F) :
      PowerSeries.mk (conv a b) = PowerSeries.mk a * PowerSeries.mk b := by
    apply PowerSeries.ext
    intro n
    rw [PowerSeries.coeff_mk, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i (PowerSeries.mk a) *
          PowerSeries.coeff j (PowerSeries.mk b))]
    simp [conv]
  have hcut (a b : ℕ → F) (e f : ℕ) (ha : cutoff a e) (hb : cutoff b f) :
      cutoff (conv a b) (e + f) := by
    intro n hn
    unfold conv
    apply Finset.sum_eq_zero
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases h : e < i
    · simp [ha i h]
    · have h' : f < n - i := by omega
      simp [hb (n - i) h']
  have h₁ : conv d₁ f₁ = p₁ := funext hf₁
  have h₂ : conv d₂ f₂ = p₂ := funext hf₂
  have hm₁ : PowerSeries.mk d₁ * PowerSeries.mk f₁ = PowerSeries.mk p₁ := by
    rw [← hmk, h₁]
  have hm₂ : PowerSeries.mk d₂ * PowerSeries.mk f₂ = PowerSeries.mk p₂ := by
    rw [← hmk, h₂]
  have hc₁ : ∀ n, conv (conv d₁ d₂) f₁ n = conv d₂ p₁ n := by
    intro n
    have h : PowerSeries.mk (conv (conv d₁ d₂) f₁) =
        PowerSeries.mk (conv d₂ p₁) := by
      simp only [hmk]
      rw [mul_comm (PowerSeries.mk d₁) (PowerSeries.mk d₂), mul_assoc, hm₁]
    simpa only [PowerSeries.coeff_mk] using congrArg (PowerSeries.coeff n) h
  have hc₂ : ∀ n, conv (conv d₁ d₂) f₂ n = conv d₁ p₂ n := by
    intro n
    have h : PowerSeries.mk (conv (conv d₁ d₂) f₂) =
        PowerSeries.mk (conv d₁ p₂) := by
      simp only [hmk]
      rw [mul_assoc, hm₂]
    simpa only [PowerSeries.coeff_mk] using congrArg (PowerSeries.coeff n) h
  have hd : conv d₁ d₂ 0 = 1 := by simp [conv, hd₁, hd₂]
  have hcp₁ : cutoff (conv d₂ p₁) (b₁ + e₂) := by
    rw [Nat.add_comm b₁ e₂]
    exact hcut d₂ p₁ e₂ b₁ he₂ hp₁
  have hcp₂ : cutoff (conv d₁ p₂) (b₂ + e₁) := by
    rw [Nat.add_comm b₂ e₁]
    exact hcut d₁ p₂ e₁ b₂ he₁ hp₂
  exact common_denominator F f₁ f₂ (conv d₁ d₂) (conv d₂ p₁) (conv d₁ p₂)
    (b₁ + e₂) (b₂ + e₁) hd hcp₁ hcp₂ hc₁ hc₂ hprefix

end APEXObservabilityProofs

namespace APEXObservabilityProofs

theorem compression : APEXObservabilityContracts.Compression := by
  intro V W instV normV instW normW R J A hRJ hP
  let P : V →L[ℝ] V := ContinuousLinearMap.id ℝ V - J.comp R
  have hRP : R.comp P = 0 := by
    ext x
    change R (x - J (R x)) = 0
    rw [map_sub]
    have hx : R (J (R x)) = R x := by
      have h := congrArg (fun f : W →L[ℝ] W => f (R x)) hRJ
      simpa using h
    rw [hx, sub_self]
  have hBP (B : W →L[ℝ] W) : (B.comp R).comp P = 0 := by
    ext x
    have hx : R (P x) = 0 := by
      have h := congrArg (fun f : V →L[ℝ] W => f x) hRP
      simpa using h
    simp [ContinuousLinearMap.comp_apply, hx]
  have hfactor (B : W →L[ℝ] W) :
      (R.comp A - B.comp R).comp P = (R.comp A).comp P := by
    ext x
    have hx : (B.comp R).comp P x = 0 := by
      have h := congrArg (fun f : V →L[ℝ] W => f x) (hBP B)
      simpa using h
    simp [ContinuousLinearMap.comp_apply, hx]
  have heq : R.comp A - ((R.comp A).comp J).comp R = (R.comp A).comp P := by
    ext x
    simp [P, ContinuousLinearMap.comp_apply]
  constructor
  · intro B
    calc
      ‖(R.comp A).comp P‖ = ‖(R.comp A - B.comp R).comp P‖ := by rw [hfactor B]
      _ ≤ ‖R.comp A - B.comp R‖ * ‖P‖ := ContinuousLinearMap.opNorm_comp_le _ P
      _ ≤ ‖R.comp A - B.comp R‖ := by
        have hn := norm_nonneg (R.comp A - B.comp R)
        nlinarith [hP]
  · rw [heq]

end APEXObservabilityProofs

namespace APEXObservabilityProofs

theorem hilbert_projection : APEXObservabilityContracts.HilbertProjection := by
  intro V W instV innerV completeV instW innerW completeW R hR
  apply (ContinuousLinearMap.opNorm_le_iff (by norm_num : (0 : ℝ) ≤ 1)).2
  intro x
  let y : V := R.adjoint (R x)
  let z : V := x - y
  have hy : R y = R x := by
    change (R.comp R.adjoint) (R x) = R x
    rw [hR]
    rfl
  have hz : R z = 0 := by
    dsimp [z]
    rw [map_sub, hy, sub_self]
  have horth : @inner ℝ V _ z y = 0 := by
    change @inner ℝ V _ z (R.adjoint (R x)) = 0
    rw [ContinuousLinearMap.adjoint_inner_right, hz]
    simp
  have hpyth : ‖z + y‖ * ‖z + y‖ = ‖z‖ * ‖z‖ + ‖y‖ * ‖y‖ :=
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜 := ℝ) z y horth
  have hx : z + y = x := by
    dsimp [z]
    simp [y]
  have hnorm : ‖z‖ ≤ ‖x‖ := by
    rw [hx] at hpyth
    have hy_nonneg : 0 ≤ ‖y‖ * ‖y‖ := mul_nonneg (norm_nonneg y) (norm_nonneg y)
    nlinarith [norm_nonneg (z : V), norm_nonneg (x : V), hpyth, hy_nonneg]
  have haction : (ContinuousLinearMap.id ℝ V - R.adjoint.comp R) x = z := by
    change x - R.adjoint (R x) = z
    rfl
  rw [haction]
  nlinarith [hnorm, norm_nonneg (x : V)]

end APEXObservabilityProofs

namespace APEXObservabilityProofs

theorem noise : APEXObservabilityContracts.NoiseObstruction := by
  intro E _ _ x y ε h
  let z : E := (1 / 2 : ℝ) • (x + y)
  have h₁ : z - x = (1 / 2 : ℝ) • (y - x) := by
    dsimp [z]
    module
  have h₂ : z - y = (1 / 2 : ℝ) • (x - y) := by
    dsimp [z]
    module
  refine ⟨z, ?_, ?_⟩
  · rw [h₁, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ)), norm_sub_rev y x]
    linarith
  · rw [h₂, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    linarith

end APEXObservabilityProofs

namespace APEXObservabilityProofs

theorem nearest : APEXObservabilityContracts.NearestPrediction := by
  intro E _ x y z ε δ hδ hx hε
  have ht : ‖x - y‖ ≤ ‖x - z‖ + ‖z - y‖ := by
    calc
      ‖x - y‖ = ‖(x - z) + (z - y)‖ := by
        congr 1
        abel
      _ ≤ ‖x - z‖ + ‖z - y‖ := norm_add_le _ _
  rw [norm_sub_rev x z] at ht
  linarith

end APEXObservabilityProofs

example : APEXObservabilityContracts.NoiseObstruction := APEXObservabilityProofs.noise
#print axioms APEXObservabilityProofs.noise

example : APEXObservabilityContracts.NearestPrediction := APEXObservabilityProofs.nearest
#print axioms APEXObservabilityProofs.nearest

example : APEXObservabilityContracts.PrefixCertificate := APEXObservabilityProofs.prefix
#print axioms APEXObservabilityProofs.prefix

example : APEXObservabilityContracts.CommonDenominator := APEXObservabilityProofs.common_denominator
#print axioms APEXObservabilityProofs.common_denominator

example : APEXObservabilityContracts.HeatUpper := APEXObservabilityProofs.heat_upper
#print axioms APEXObservabilityProofs.heat_upper

example : APEXObservabilityContracts.Compression := APEXObservabilityProofs.compression
#print axioms APEXObservabilityProofs.compression

example : APEXObservabilityContracts.HilbertProjection := APEXObservabilityProofs.hilbert_projection
#print axioms APEXObservabilityProofs.hilbert_projection

example : APEXObservabilityContracts.LensFamilyDecay := APEXObservabilityProofs.lens_decay
#print axioms APEXObservabilityProofs.lens_decay

example : APEXObservabilityContracts.LensFamilyBlindness := APEXObservabilityProofs.lens_blindness
#print axioms APEXObservabilityProofs.lens_blindness

namespace APEXObservabilityProofs
open APEXObservabilityContracts

-- The certified upper estimate controls the tail after removing one coefficient.
private theorem obs_lower_upper_shift (K : ℕ) (t : ℝ) (ht : 0 < t)
    (hthreshold : Real.log (16 * ((K : ℝ) + 1)^2) / (2 * ((K : ℝ) + 1)) ≤ t) :
    upper (K+1) t ≤ Real.exp (-t * eigenvalue K) / 3 := by
  let a : ℝ := (K : ℝ) + 1
  let b : ℝ := (K : ℝ) + 2
  let r : ℝ := ratio K t
  let s : ℝ := ratio (K+1) t
  let E : ℝ := Real.exp (-t * eigenvalue K)
  have ha : 1 ≤ a := by
    dsimp [a]
    linarith only [(Nat.cast_nonneg K : (0:ℝ) ≤ (K:ℝ))]
  have ha2 : 1 ≤ a^2 := by
    nlinarith only [ha, sq_nonneg (a-1)]
  have hpos : 0 < 16*a^2 := by positivity
  have hpos2 : 0 < 2*a := by positivity
  have hlog : Real.log (16*a^2) ≤ t*(2*a) :=
    (div_le_iff₀ hpos2).mp hthreshold
  have hr0 : 0 ≤ r := le_of_lt (Real.exp_pos _)
  have hrbound : r ≤ 1/(16*a^2) := by
    calc
      r = Real.exp (-2*t*a) := rfl
      _ = Real.exp (-(t*(2*a))) := by congr 1; ring
      _ ≤ Real.exp (-Real.log (16*a^2)) := Real.exp_le_exp.mpr (neg_le_neg hlog)
      _ = 1/(16*a^2) := by rw [Real.exp_neg, Real.exp_log hpos, one_div]
  have hscaled : r*(16*a^2) ≤ 1 := (le_div_iff₀ hpos).mp hrbound
  have hrsmall : r ≤ (1:ℝ)/16 := by
    have h : r*16 ≤ r*(16*a^2) :=
      mul_le_mul_of_nonneg_left (by linarith only [ha2]) hr0
    linarith only [h, hscaled]
  have hs0 : 0 ≤ s := le_of_lt (Real.exp_pos _)
  have hsle : s ≤ r := by
    dsimp only [s, r, ratio]
    apply Real.exp_le_exp.mpr
    rw [Nat.cast_add, Nat.cast_one]
    nlinarith only [ht]
  have hssmall : s ≤ (1:ℝ)/16 := hsle.trans hrsmall
  have hden : (15:ℝ)/16 ≤ 1-s := by linarith only [hssmall]
  have hden0 : 0 < 1-s := lt_of_lt_of_le (by norm_num) hden
  have hpow : ((15:ℝ)/16)^3 ≤ (1-s)^3 :=
    pow_le_pow_left₀ (by norm_num) hden 3
  have hfac : (1+s)/(1-s)^3 ≤ (4:ℝ)/3 := by
    apply (div_le_iff₀ (pow_pos hden0 3)).2
    linarith only [hssmall, hpow]
  have hfac0 : 0 ≤ (1+s)/(1-s)^3 :=
    div_nonneg (by linarith only [hs0]) (pow_nonneg hden0.le 3)
  have hbb : b^2 ≤ 4*a^2 := by
    have hb : 0 ≤ b := by positivity
    have hba : b ≤ 2*a := by
      dsimp [a,b]
      linarith only [(Nat.cast_nonneg K : (0:ℝ) ≤ (K:ℝ))]
    calc
      b^2 ≤ (2*a)^2 := pow_le_pow_left₀ hb hba 2
      _ = 4*a^2 := by ring
  have he : 0 < E := Real.exp_pos _
  have hexp : Real.exp (-t * eigenvalue (K+1)) ≤ E*r := by
    dsimp only [E, r, ratio, eigenvalue]
    rw [← Real.exp_add, Nat.cast_add, Nat.cast_one]
    apply Real.exp_le_exp.mpr
    nlinarith only [ht]
  have hprod : b^2 * Real.exp (-t * eigenvalue (K+1)) ≤ E/4 := by
    calc
      _ ≤ (4*a^2)*(E*r) :=
        mul_le_mul hbb hexp (le_of_lt (Real.exp_pos _)) (by positivity)
      _ = E*(r*(16*a^2))/4 := by ring
      _ ≤ E*1/4 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hscaled he.le) (by norm_num)
      _ = E/4 := by ring
  calc
    upper (K+1) t = (b^2 * Real.exp (-t * eigenvalue (K+1))) * ((1+s)/(1-s)^3) := by
      dsimp only [upper, b, s]
      rw [Nat.cast_add, Nat.cast_one]
      ring
    _ ≤ (E/4)*((4:ℝ)/3) := mul_le_mul hprod hfac hfac0 (div_nonneg he.le (by norm_num))
    _ = E/3 := by ring

theorem heat_lower : APEXObservabilityContracts.HeatLower := by
  intro d K t _hK ht hd hz hnonzero hthreshold
  let d' : ℕ → ℤ := fun k => if k = K then 0 else d k
  have hd' : MultiplicityBound d' := by
    intro k
    by_cases h : k = K
    · simp only [d', ite_eq_left h, Int.cast_zero, abs_zero]
      positivity
    · simpa only [d', ite_eq_right h] using hd k
  have hz' : ∀ k < K+1, d' k = 0 := by
    intro k hk
    by_cases h : k = K
    · simp [d', h]
    · simp [d', h, hz k (by omega)]
  obtain ⟨hfull, _⟩ := heat_upper d K t ht hd hz
  obtain ⟨hfull', hupper'⟩ := heat_upper d' (K+1) t ht hd' hz'
  have hrem : |heat d' t| ≤ Real.exp (-t * eigenvalue K)/3 :=
    hupper'.trans (obs_lower_upper_shift K t ht hthreshold)
  have hpref : (∑ k ∈ Finset.range K, heatTerm d t k) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    simp [heatTerm, hz k (Finset.mem_range.mp hk)]
  have hpref1 : (∑ k ∈ Finset.range (K+1), heatTerm d t k) = heatTerm d t K := by
    rw [Finset.sum_range_succ, hpref, zero_add]
  have hpref' : (∑ k ∈ Finset.range (K+1), heatTerm d' t k) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    simp [heatTerm, hz' k (Finset.mem_range.mp hk)]
  have htseq : (fun j : ℕ => heatTerm d t (j+(K+1))) =
      (fun j : ℕ => heatTerm d' t (j+(K+1))) := by
    funext j
    have hj : j+(K+1) ≠ K := by omega
    simp only [heatTerm, d', ite_eq_right hj]
  have hsplit := hfull.sum_add_tsum_nat_add (K+1)
  have hsplit' := hfull'.sum_add_tsum_nat_add (K+1)
  rw [hpref1] at hsplit
  rw [hpref', zero_add] at hsplit'
  change heatTerm d t K + (∑' j : ℕ, heatTerm d t (j+(K+1))) = heat d t at hsplit
  change (∑' j : ℕ, heatTerm d' t (j+(K+1))) = heat d' t at hsplit'
  have htailEq : (∑' j : ℕ, heatTerm d t (j+(K+1))) =
      (∑' j : ℕ, heatTerm d' t (j+(K+1))) := congrArg (fun f : ℕ → ℝ => ∑' j, f j) htseq
  rw [htailEq, hsplit'] at hsplit
  have hheadcoef : (1:ℝ) ≤ |(d K : ℝ)| := by
    have hi : (1:ℤ) ≤ |d K| := by
      rcases lt_or_gt_of_ne hnonzero with hn | hp
      · rw [abs_of_neg hn]
        omega
      · rw [abs_of_pos hp]
        omega
    exact_mod_cast hi
  have he : 0 < Real.exp (-t * eigenvalue K) := Real.exp_pos _
  have hhead : Real.exp (-t * eigenvalue K) ≤ |heatTerm d t K| := by
    rw [heatTerm, abs_mul, abs_of_pos he]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hheadcoef he.le
  have hsub : heat d t - heat d' t = heatTerm d t K := by linarith only [hsplit]
  have htri := abs_sub (heat d t) (heat d' t)
  rw [hsub] at htri
  exact ⟨hfull, by linarith only [hhead, hrem, htri, he]⟩

end APEXObservabilityProofs

example : APEXObservabilityContracts.HeatLower := APEXObservabilityProofs.heat_lower
#print axioms APEXObservabilityProofs.heat_lower
