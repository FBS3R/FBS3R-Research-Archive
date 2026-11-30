import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# FBS3R-W076 (2026-08-10, *Finite Dilation Algebra of Round Euclidean B⁴/S³ Valuation Profiles:
Exact Invariants and Executed Homogeneous Null Tests*)

Audit claim `FBS3R-W076#2` (status OPEN). Original audit text:
«Полные инварианты на страте положительного носителя; нормальная форма двух ветвей.»
Paper Thm VI.6: *for a fixed support `S = {s₁ < … < s_k}`, `k ≥ 2`, `G = ℝ²` acts on `C_S = (ℝ_{>0})^k`
by `(α,β)·c_i = e^{α+βs_i} c_i`; the action is free and `C_S/G` has dimension `k − 2`.*
Thm VI.10: *for two active weights `s₋ < s₊`, `Δ = s₊ − s₋`, `s̄ = (s₋+s₊)/2`, there is a unique
crossover `x×` where the two branch contributions are equal, `p₊(x) = 1/(1+e^{−Δ(x−x×)})` and
`κ₁(x) = s̄ + (Δ/2) tanh(Δ(x−x×)/2)`.*

## Proved
* `action_free`: the action is free (`(α,β)·c = c` for one `c` forces `α = β = 0`), for
  `k ≥ 2` distinct weights.
* `finrank_quotient`: in logarithmic coordinates `u_i = ln c_i` the orbits are the cosets of
  `V = span{1, s}` and `finrank (ℝ^k ⧸ V) = k − 2` (the action is the translation by `V`:
  `log_action`).
* `crossover_unique`, `two_branch_normal_form`: Thm VI.10 exactly, with
  `x× = ln(c₋/c₊)/Δ`, where the branch contributions are `c_± e^{s_± x}`.
* `orbit_iff`, `Φ_eq_iff`, `Φ_surjective`, `orbitEquiv`, `thm_VI_6`: the class `[ln c] ∈ ℝ^k ⧸ V`
  is a complete invariant of the orbits on `C_S`, every class is attained, so the orbit space
  `Quot (SameOrbit s)` is in bijection with `ℝ^k ⧸ V`, of dimension `k − 2` (Thm VI.6 exactly:
  free action + quotient of dimension `k − 2`).
Not formalised: the topology/smooth structure of the orbit space (only the bijection with the
vector space `ℝ^k ⧸ V` is given) and the paper's explicit choice of quotient coordinates.
-/

namespace APEX.Archive.W076

open Real Module

variable {k : ℕ}

/-- Action of `(α, β)` on positive coefficient vectors. -/
noncomputable def act (s : Fin k → ℝ) (α β : ℝ) (c : Fin k → ℝ) : Fin k → ℝ :=
  fun i => Real.exp (α + β * s i) * c i

theorem action_free (s : Fin k → ℝ) (hs : Function.Injective s) (hk : 2 ≤ k)
    (c : Fin k → ℝ) (hc : ∀ i, 0 < c i) (α β : ℝ) (h : act s α β c = c) : α = 0 ∧ β = 0 := by
  have e : ∀ i, α + β * s i = 0 := by
    intro i
    have hi := congrFun h i
    simp only [act] at hi
    have : Real.exp (α + β * s i) = 1 := by
      have hci := (hc i).ne'
      field_simp at hi; linarith [hi]
    simpa using this
  have i0 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by simp
  have h0 := e ⟨0, by omega⟩
  have h1 := e ⟨1, by omega⟩
  have hne : s ⟨0, by omega⟩ ≠ s ⟨1, by omega⟩ := fun h => i0 (hs h)
  have hb : β = 0 := by
    have : β * (s ⟨0, by omega⟩ - s ⟨1, by omega⟩) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd (sub_eq_zero.mp h) hne
  exact ⟨by rw [hb] at h0; linarith, hb⟩

/-- In log coordinates the action is translation by `α·1 + β·s`. -/
theorem log_action (s : Fin k → ℝ) (α β : ℝ) (c : Fin k → ℝ) (hc : ∀ i, 0 < c i) :
    (fun i => Real.log (act s α β c i)) =
      (fun i => Real.log (c i)) + (α • (fun _ => (1 : ℝ)) + β • s) := by
  funext i
  simp only [act, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
  rw [Real.log_mul (Real.exp_pos _).ne' (hc i).ne', Real.log_exp]; ring

/-- The orbit directions `span{1, s}`. -/
def V (s : Fin k → ℝ) : Submodule ℝ (Fin k → ℝ) := Submodule.span ℝ (Set.range ![fun _ => 1, s])

theorem finrank_quotient (s : Fin k → ℝ) (hs : Function.Injective s) (hk : 2 ≤ k) :
    finrank ℝ ((Fin k → ℝ) ⧸ V s) = k - 2 := by
  have hli : LinearIndependent ℝ ![(fun _ => (1 : ℝ)), s] := by
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have i0 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by simp
    have h0 := congrFun hab ⟨0, by omega⟩
    have h1 := congrFun hab ⟨1, by omega⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, Pi.zero_apply] at h0 h1
    have hne : s ⟨0, by omega⟩ ≠ s ⟨1, by omega⟩ := fun h => i0 (hs h)
    have hb : b = 0 := by
      have : b * (s ⟨0, by omega⟩ - s ⟨1, by omega⟩) = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd (sub_eq_zero.mp h) hne
    exact ⟨by rw [hb] at h0; linarith, hb⟩
  have h2 : finrank ℝ (V s) = 2 := by
    rw [V, finrank_span_eq_card hli, Fintype.card_fin]
  have := Submodule.finrank_quotient_add_finrank (V s)
  rw [h2, Module.finrank_fin_fun] at this
  omega

/-! ### Thm VI.10: two-branch normal form -/

/-- The two contributions are equal exactly at the crossover `x× = ln(c₋/c₊)/Δ`. -/
theorem crossover_unique (cm cp sm sp x : ℝ) (hm : 0 < cm) (hp : 0 < cp) (hs : sm < sp) :
    cm * Real.exp (sm * x) = cp * Real.exp (sp * x) ↔ x = Real.log (cm / cp) / (sp - sm) := by
  have hΔ : 0 < sp - sm := by linarith
  constructor
  · intro h
    have : Real.exp ((sp - sm) * x) = cm / cp := by
      rw [eq_div_iff hp.ne', sub_mul, Real.exp_sub]
      field_simp; rw [mul_comm x sm]; linarith [h]
    rw [← this, Real.log_exp]; field_simp
  · intro h
    have : Real.exp ((sp - sm) * x) = cm / cp := by
      rw [h, mul_div_cancel₀ _ hΔ.ne', Real.exp_log (div_pos hm hp)]
    rw [sub_mul, Real.exp_sub, div_eq_div_iff (Real.exp_pos _).ne' hp.ne'] at this
    linarith

theorem two_branch_normal_form (cm cp sm sp x : ℝ) (hm : 0 < cm) (hp : 0 < cp) (hs : sm < sp) :
    let Δ := sp - sm
    let xx := Real.log (cm / cp) / Δ
    cp * Real.exp (sp * x) / (cm * Real.exp (sm * x) + cp * Real.exp (sp * x))
        = 1 / (1 + Real.exp (-(Δ * (x - xx)))) ∧
    (sm * (cm * Real.exp (sm * x)) + sp * (cp * Real.exp (sp * x))) /
        (cm * Real.exp (sm * x) + cp * Real.exp (sp * x))
        = (sm + sp) / 2 + Δ / 2 * Real.tanh (Δ * (x - xx) / 2) := by
  intro Δ xx
  have hΔ : 0 < Δ := by simp only [Δ]; linarith
  have hxx : Real.exp (Δ * xx) = cm / cp := by
    simp only [xx]; rw [mul_div_cancel₀ _ hΔ.ne', Real.exp_log (div_pos hm hp)]
  -- r := e^{-Δ (x - xx)} = (cm/cp) e^{-Δ x}
  have hr : Real.exp (-(Δ * (x - xx))) * (cp * Real.exp (sp * x)) = cm * Real.exp (sm * x) := by
    have : -(Δ * (x - xx)) = Δ * xx + (sm * x - sp * x) := by simp only [Δ]; ring
    rw [this, Real.exp_add, hxx, Real.exp_sub]
    field_simp
  have hE : 0 < cp * Real.exp (sp * x) := by positivity
  have hF : 0 < cm * Real.exp (sm * x) := by positivity
  set r := Real.exp (-(Δ * (x - xx))) with hrdef
  have hrpos : 0 < r := Real.exp_pos _
  have hsum : cm * Real.exp (sm * x) + cp * Real.exp (sp * x) = (1 + r) * (cp * Real.exp (sp * x)) := by
    rw [← hr]; ring
  refine ⟨?_, ?_⟩
  · rw [hsum]; field_simp
  · -- tanh(y/2) with y = Δ(x−xx): tanh(y/2) = (1 - r)/(1 + r) where r = e^{-y}
    have ht : Real.tanh (Δ * (x - xx) / 2) = (1 - r) / (1 + r) := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      have e2 : r = Real.exp (-(Δ * (x - xx) / 2)) * Real.exp (-(Δ * (x - xx) / 2)) := by
        rw [hrdef, ← Real.exp_add]; ring_nf
      have hpos := Real.exp_pos (Δ * (x - xx) / 2)
      have hinv : Real.exp (-(Δ * (x - xx) / 2)) = (Real.exp (Δ * (x - xx) / 2))⁻¹ := Real.exp_neg _
      rw [e2, hinv]
      field_simp
    rw [ht, hsum, ← hr]
    have h1r : 0 < 1 + r := by linarith
    field_simp
    simp only [Δ]; ring

/-! ### Thm VI.6: the orbit space is `ℝ^k ⧸ span{1, s}` (complete invariants) -/

/-- Componentwise logarithm. -/
noncomputable def logv (c : Fin k → ℝ) : Fin k → ℝ := fun i => Real.log (c i)

theorem mem_V_iff (s : Fin k → ℝ) (w : Fin k → ℝ) :
    w ∈ V s ↔ ∃ α β : ℝ, w = α • (fun _ => (1 : ℝ)) + β • s := by
  rw [V, Submodule.mem_span_range_iff_exists_fun ℝ]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f 0, f 1, ?_⟩
    rw [← hf, Fin.sum_univ_two]; rfl
  · rintro ⟨α, β, rfl⟩
    exact ⟨![α, β], by rw [Fin.sum_univ_two]; rfl⟩

/-- Two positive vectors lie in the same orbit iff their logarithms differ by an element of
`V = span{1, s}`. -/
theorem orbit_iff (s : Fin k → ℝ) (c c' : Fin k → ℝ) (hc : ∀ i, 0 < c i) (hc' : ∀ i, 0 < c' i) :
    (∃ α β, act s α β c = c') ↔ logv c' - logv c ∈ V s := by
  rw [mem_V_iff]
  constructor
  · rintro ⟨α, β, rfl⟩
    refine ⟨α, β, ?_⟩
    have := log_action s α β c hc
    unfold logv
    rw [this, add_sub_cancel_left]
  · rintro ⟨α, β, h⟩
    refine ⟨α, β, ?_⟩
    funext i
    have hi := congrFun h i
    simp only [logv, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one] at hi
    simp only [act]
    rw [← hi, Real.exp_sub, Real.exp_log (hc' i), Real.exp_log (hc i)]
    field_simp [(hc i).ne']

/-- Positive coefficient vectors `C_S = (ℝ_{>0})^k`. -/
def Pos (k : ℕ) := {c : Fin k → ℝ // ∀ i, 0 < c i}

/-- The orbit relation of the `ℝ²`-action. -/
def SameOrbit (s : Fin k → ℝ) (c c' : Pos k) : Prop := ∃ α β, act s α β c.1 = c'.1

/-- The invariant map `C_S → ℝ^k ⧸ V`, `c ↦ [log c]`. -/
noncomputable def Φ (s : Fin k → ℝ) (c : Pos k) : (Fin k → ℝ) ⧸ V s :=
  Submodule.Quotient.mk (logv c.1)

/-- **Complete invariant**: `Φ c = Φ c'` iff `c` and `c'` are in the same orbit. -/
theorem Φ_eq_iff (s : Fin k → ℝ) (c c' : Pos k) : Φ s c = Φ s c' ↔ SameOrbit s c c' := by
  rw [Φ, Φ, Submodule.Quotient.eq', SameOrbit, orbit_iff s c.1 c'.1 c.2 c'.2, neg_add_eq_sub]

theorem Φ_surjective (s : Fin k → ℝ) : Function.Surjective (Φ s) := by
  intro q
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective (V s) q
  refine ⟨⟨fun i => Real.exp (w i), fun i => Real.exp_pos _⟩, ?_⟩
  have : logv (fun i => Real.exp (w i)) = w := by
    funext i; simp only [logv, Real.log_exp]
  simp only [Φ]; rw [this]

/-- **Thm VI.6 (orbit space).** The orbit space `C_S / ℝ²` is in bijection with the real vector
space `ℝ^k ⧸ span{1, s}`. -/
noncomputable def orbitEquiv (s : Fin k → ℝ) :
    Quot (SameOrbit s) ≃ (Fin k → ℝ) ⧸ V s :=
  Equiv.ofBijective (Quot.lift (Φ s) (fun a b h => (Φ_eq_iff s a b).2 h))
    ⟨by
      intro a b hab
      induction a using Quot.ind
      induction b using Quot.ind
      exact Quot.sound ((Φ_eq_iff s _ _).1 hab),
     by
      intro q
      obtain ⟨c, hc⟩ := Φ_surjective s q
      exact ⟨Quot.mk _ c, hc⟩⟩

/-- **Thm VI.6 (EXACT).** For `k ≥ 2` distinct weights the action is free and the orbit space is
in bijection (via `[log c]`, a complete invariant) with a real vector space of dimension `k − 2`. -/
theorem thm_VI_6 (s : Fin k → ℝ) (hs : Function.Injective s) (hk : 2 ≤ k) :
    (∀ c : Fin k → ℝ, (∀ i, 0 < c i) → ∀ α β, act s α β c = c → α = 0 ∧ β = 0) ∧
    (∀ c c' : Pos k, Φ s c = Φ s c' ↔ SameOrbit s c c') ∧
    Nonempty (Quot (SameOrbit s) ≃ (Fin k → ℝ) ⧸ V s) ∧
    finrank ℝ ((Fin k → ℝ) ⧸ V s) = k - 2 :=
  ⟨fun c hc α β h => action_free s hs hk c hc α β h, Φ_eq_iff s, ⟨orbitEquiv s⟩,
    finrank_quotient s hs hk⟩

end APEX.Archive.W076


