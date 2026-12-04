import APEX.Transfer.UniversalWalks

/-!
# Universal rationality of spectral moments for nearest-neighbour constraint automata

**Setting.**  `Q` is any finite set of local states, `R : Q → Q → Prop` any relation (the allowed
ordered nearest-neighbour pairs `(left, right)`; not assumed symmetric or reflexive) and
`H : Q → Q → Prop` any relation (the allowed single-site moves `a ↦ b`; e.g. `H = (≠)`).

* Open chain of `n` sites: configurations `x : Fin n → Q` with `R (x i) (x (i+1))` for
  `i + 1 < n`; `chainMat R H n` is the adjacency matrix of the graph in which `x → y` iff `x, y`
  differ at exactly one site `j` and `H (x j) (y j)` (PXP-type dynamics: a site may change only
  if the new configuration is still legal).
* Ring of `n` sites: configurations with `R (x i) (x (i+1 mod n))` for all `i`
  (for `n = 1` this means `R (x 0) (x 0)`); `ringMat R H n` likewise.
* `T0 R` is the `Q × Q` 0/1 matrix of `R` (the transfer matrix of constant trajectories) and the
  denominator is `det (1 - z T0) = (T0 R).charpolyRev ∈ ℤ[z]`.

**Theorems.**  For every `k ≥ 1` (even or odd) there are polynomials `P, P' ∈ ℤ[z]` with
* `chain_rational` : `(∑ₙ Tr (chainMat R H n)^k zⁿ) · det(1 - z T0)^(⌊k/2⌋+1) = P`,
* `ring_rational`  : `(∑ₙ Tr (ringMat R H n)^k zⁿ) · det(1 - z T0)^(⌊k/2⌋+1) = P'`,
identities of formal power series over `ℤ`.  So both series are rational with denominator
dividing `det(1 - z T0)^(⌊k/2⌋+1)`.  This is the `universal-automaton` statement (as a
divisibility statement; it cannot be an equality in general: e.g. the exponent drops for
degenerate `R`, and odd moments vanish when `H` is bipartite).  PXP is `Q = Bool`,
`R a b = ¬(a ∧ b)`, `H = (≠)`, where `det(1 - z T0) = 1 - z - z²`.

Proof: closed walks = arrays of site trajectories (`UniversalWalks`), transfer recursion, and
the strong induction on the used time labels of `UniversalCore` (each non-constant trajectory
uses at least two time labels; the constant ones are eliminated with `adj(1 - z T0)`).
For the ring we fix the trajectory of site `0` (initial weight `w = 𝟙_{s}`) and close the cycle.
-/

namespace APEX.Transfer.Universal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset PowerSeries

variable {Q : Type*} [Fintype Q] [DecidableEq Q]
variable (R H : Q → Q → Prop) [DecidableRel R] [DecidableRel H]
variable {k : ℕ}

/-- Open-chain legality. -/
def LegChain {n : ℕ} (x : Fin n → Q) : Prop :=
  ∀ i : Fin n, ∀ h : i.val + 1 < n, R (x i) (x ⟨i.val + 1, h⟩)

/-- Ring legality (periodic boundary conditions). -/
def LegRing {n : ℕ} (x : Fin n → Q) : Prop := ∀ i : Fin n, R (x i) (x (finRotate n i))

instance {n : ℕ} : DecidablePred (LegChain R (n := n)) := fun _ => by
  unfold LegChain; infer_instance
instance {n : ℕ} : DecidablePred (LegRing R (n := n)) := fun _ => by
  unfold LegRing; infer_instance

/-- Adjacency matrix of the open-chain automaton with single-site moves. -/
def chainMat (n : ℕ) := adjMat H (LegChain R (n := n))

/-- Adjacency matrix of the ring automaton with single-site moves. -/
def ringMat (n : ℕ) := adjMat H (LegRing R (n := n))

lemma legChain_iff {n : ℕ} (a : Fin n → Traj Q k) :
    (∀ t, LegChain R (fun j => a j t)) ↔ CC R a :=
  ⟨fun h i hi t => h t i hi, fun h t i hi => h i hi t⟩

lemma legRing_iff {m : ℕ} (a : Fin (m + 1) → Traj Q k) :
    (∀ t, LegRing R (fun j => a j t)) ↔ CC R a ∧ Compat R (a (Fin.last m)) (a 0) := by
  have h1 : (∀ t, LegRing R (fun j => a j t)) ↔
      ∀ i, Compat R (a i) (a (finRotate (m + 1) i)) :=
    ⟨fun h i t => h t i, fun h t i => h i t⟩
  rw [h1]
  constructor
  · intro h
    refine ⟨fun i hi => ?_, ?_⟩
    · have e := finRotate_of_lt (n := m) (k := i.val) (by omega)
      have := h ⟨i.val, by omega⟩
      rw [e] at this
      exact this
    · have := h (Fin.last m)
      rwa [finRotate_last] at this
  · rintro ⟨hc, hl⟩ i
    by_cases hi : i = Fin.last m
    · subst hi; rw [finRotate_last]; exact hl
    · have hlt : i.val < m := by
        have := Fin.val_lt_last hi; simpa using this
      have e := finRotate_of_lt (n := m) (k := i.val) hlt
      have := hc i (by omega)
      rw [show i = ⟨i.val, by omega⟩ from rfl, e]
      exact this

lemma sum_arrays_zero [NeZero k] (P : (Fin 0 → Traj Q k) → Prop) [DecidablePred P] :
    (∑ a : Fin 0 → Traj Q k, if PD a ∧ U a = univ ∧ P a then (1 : ℤ) else 0) = 0 := by
  refine sum_eq_zero (fun a _ => if_neg ?_)
  rintro ⟨-, h, -⟩
  have : (0 : Fin k) ∈ U a := by rw [h]; exact mem_univ _
  simp [U] at this

theorem chain_trace [NeZero k] (n : ℕ) :
    Matrix.trace (chainMat R H n ^ k) = ∑ β : Traj Q k, g R H (fun _ => 1) n β univ := by
  rw [chainMat, trace_adjMat_pow]
  simp_rw [legChain_iff]
  cases n with
  | zero =>
    simp only [g, sum_const_zero]
    exact sum_arrays_zero _
  | succ n =>
    simp_rw [g_succ_eq_count]
    unfold count
    rw [sum_comm]
    refine sum_congr rfl (fun a _ => ?_)
    rw [sum_eq_single (a (Fin.last n))]
    · refine if_congr ?_ rfl rfl
      tauto
    · intro β _ hβ
      rw [if_neg]
      rintro ⟨-, -, -, -, h⟩
      exact hβ h.symm
    · simp

/-- Initial weight selecting the trajectory `s` of site `0`. -/
def wsel (s : Traj Q k) : Traj Q k → ℤ := fun γ => if γ = s then 1 else 0

theorem ring_trace [NeZero k] (n : ℕ) :
    Matrix.trace (ringMat R H n ^ k) = ∑ s : Traj Q k, ∑ β : Traj Q k,
      (if Compat R β s then g R H (wsel s) n β univ else 0) := by
  rw [ringMat, trace_adjMat_pow]
  cases n with
  | zero =>
    simp only [g, ite_self, sum_const_zero]
    exact sum_arrays_zero _
  | succ n =>
    simp_rw [legRing_iff, g_succ_eq_count]
    unfold count
    have e : ∀ s β : Traj Q k, (if Compat R β s then ∑ a : Fin (n + 1) → Traj Q k,
        (if PD a ∧ CC R a ∧ AllOk H a ∧ U a = univ ∧ a (Fin.last n) = β then wsel s (a 0)
          else 0) else 0) =
        ∑ a : Fin (n + 1) → Traj Q k, (if PD a ∧ CC R a ∧ AllOk H a ∧ U a = univ ∧
          a (Fin.last n) = β ∧ Compat R β s ∧ a 0 = s then 1 else 0) := by
      intro s β
      split_ifs with hc
      · refine sum_congr rfl (fun a _ => ?_)
        unfold wsel
        by_cases h1 : PD a ∧ CC R a ∧ AllOk H a ∧ U a = univ ∧ a (Fin.last n) = β
        · by_cases h2 : a 0 = s <;> simp [h1, h2, hc]
        · rw [if_neg h1, if_neg]; tauto
      · refine (sum_eq_zero (fun a _ => ?_)).symm
        rw [if_neg]; tauto
    simp_rw [e]
    symm
    conv_lhs => arg 2; ext s; rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl (fun a _ => ?_)
    rw [sum_eq_single (a 0)]
    · rw [sum_eq_single (a (Fin.last n))]
      · refine if_congr ?_ rfl rfl
        simp only [and_true]
        tauto
      · intro β _ hβ
        rw [if_neg]
        rintro ⟨-, -, -, -, h, -⟩
        exact hβ h.symm
      · simp
    · intro s _ hs
      refine sum_eq_zero (fun β _ => if_neg ?_)
      rintro ⟨-, -, -, -, -, -, h⟩
      exact hs h.symm
    · simp

/-! ### Generating series and the main theorems -/

theorem chain_series [NeZero k] :
    PowerSeries.mk (fun n => Matrix.trace (chainMat R H n ^ k)) =
      ∑ β : Traj Q k, G R H (fun _ => 1) β univ := by
  ext n
  rw [coeff_mk, chain_trace, map_sum]
  simp [G]

theorem ring_series [NeZero k] :
    PowerSeries.mk (fun n => Matrix.trace (ringMat R H n ^ k)) =
      ∑ s : Traj Q k, ∑ β : Traj Q k,
        (if Compat R β s then G R H (wsel s) β univ else 0) := by
  ext n
  rw [coeff_mk, ring_trace, map_sum]
  refine sum_congr rfl (fun s _ => ?_)
  rw [map_sum]
  refine sum_congr rfl (fun β _ => ?_)
  split_ifs <;> simp [G]

/-- **Universal denominator, open chain.**  For every finite constraint automaton `(Q, R, H)`
and every `k ≥ 1`: `(∑ₙ Tr (chainMat R H n)^k zⁿ) · det(1 - z T0)^(⌊k/2⌋+1) ∈ ℤ[z]`. -/
theorem chain_rational (hk : 1 ≤ k) :
    ∃ P : Polynomial ℤ,
      PowerSeries.mk (fun n => Matrix.trace (chainMat R H n ^ k)) *
        (((T0 R).charpolyRev : Polynomial ℤ) : PowerSeries ℤ) ^ (k / 2 + 1) =
          (P : PowerSeries ℤ) := by
  have : NeZero k := ⟨by omega⟩
  rw [chain_series]
  exact Good.sum _ _ (fun β _ => good_all R H _ β)

/-- **Universal denominator, ring (periodic boundary conditions).**  For every finite
constraint automaton `(Q, R, H)` and every `k ≥ 1`:
`(∑ₙ Tr (ringMat R H n)^k zⁿ) · det(1 - z T0)^(⌊k/2⌋+1) ∈ ℤ[z]`. -/
theorem ring_rational (hk : 1 ≤ k) :
    ∃ P : Polynomial ℤ,
      PowerSeries.mk (fun n => Matrix.trace (ringMat R H n ^ k)) *
        (((T0 R).charpolyRev : Polynomial ℤ) : PowerSeries ℤ) ^ (k / 2 + 1) =
          (P : PowerSeries ℤ) := by
  have : NeZero k := ⟨by omega⟩
  rw [ring_series]
  exact Good.sum _ _ (fun s _ => Good.sum _ _ (fun β _ =>
    Good.ite _ (fun _ => good_all R H _ β)))

/-- The denominator is `det (1 - z T0)` with `T0` the 0/1 matrix of `R`. -/
theorem charpolyRev_T0 :
    (T0 R).charpolyRev = (1 - (Polynomial.X : Polynomial ℤ) • (T0 R).map Polynomial.C).det :=
  rfl

end APEX.Transfer.Universal

