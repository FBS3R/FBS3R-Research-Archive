import APEX.Transfer.Universal

/-!
# Universal constraint automata: vanishing of odd moments for bipartite move graphs

**Theorem (`trace_relMat_pow_odd`).**  Generic: if a relation `A` on a finite type has a parity
`π : α → ZMod 2` with `A x y → π y = π x + 1`, then `Tr (relMat A)^k = 0` for every odd `k`
(a closed walk would change the parity `k` times).

**Theorem (`trace_adjMat_pow_odd`).**  If the move relation `H` is bipartite, i.e. there is
`c : Q → Bool` with `H a b → c a ≠ c b`, then for *every* legality predicate `Leg` (in
particular open chain and ring, any `R`), any `n`, and every odd `k`,
`Tr (adjMat H Leg)^k = 0`; corollaries `chain_odd_moment_eq_zero`, `ring_odd_moment_eq_zero`.
The parity used is `π x = #{j | c (x j) = true} mod 2`.

Without bipartiteness this fails: `odd_moment_ne_zero` (free 3-state automaton, `Tr A₁³ = 6`).
-/

namespace APEX.Transfer.Universal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

/-- Odd closed walks do not exist when every step flips a `ZMod 2` parity. -/
theorem trace_relMat_pow_odd {α : Type*} [Fintype α] [DecidableEq α] (A : α → α → Prop)
    [DecidableRel A] (π : α → ZMod 2) (hπ : ∀ x y, A x y → π y = π x + 1) {k : ℕ}
    (hk : Odd k) : Matrix.trace (APEX.PXP.relMat A ^ k) = 0 := by
  have : NeZero k := ⟨by rintro rfl; exact Nat.not_odd_zero hk⟩
  rw [APEX.PXP.trace_relMat_pow]
  refine sum_eq_zero (fun w _ => if_neg ?_)
  intro h
  have h1 : ∑ t : Fin k, π (w (finRotate k t)) = ∑ t : Fin k, π (w t) :=
    Equiv.sum_comp (finRotate k) (fun t => π (w t))
  have h2 : ∑ t : Fin k, π (w (finRotate k t)) = ∑ t : Fin k, π (w t) + (k : ZMod 2) := by
    rw [Finset.sum_congr rfl (fun t _ => hπ _ _ (h t)), sum_add_distrib]
    simp
  rw [h1] at h2
  have h3 : ((k : ℕ) : ZMod 2) = 0 := by
    have := congrArg (fun z => z - ∑ t : Fin k, π (w t)) h2
    simpa using this.symm
  rw [ZMod.natCast_eq_zero_iff_even] at h3
  exact (Nat.not_even_iff_odd.2 hk) h3

variable {Q : Type*} [Fintype Q] [DecidableEq Q]
variable (R H : Q → Q → Prop) [DecidableRel R] [DecidableRel H]

/-- Parity of a configuration with respect to a 2-colouring `c` of the local states. -/
def parity {n : ℕ} (c : Q → Bool) (x : Fin n → Q) : ZMod 2 :=
  ∑ j, if c (x j) = true then 1 else 0

lemma parity_step {n : ℕ} (c : Q → Bool) (hc : ∀ a b, H a b → c a ≠ c b)
    (x y : Fin n → Q) (h1 : (univ.filter (fun j => x j ≠ y j)).card = 1)
    (h2 : ∀ j, x j ≠ y j → H (x j) (y j)) : parity c y = parity c x + 1 := by
  obtain ⟨j₀, hj₀⟩ := card_eq_one.1 h1
  have hx : ∀ j, x j ≠ y j ↔ j = j₀ := by
    intro j
    have := congrArg (fun s => j ∈ s) hj₀
    simpa using this
  have key : ∀ j, (if c (y j) = true then (1 : ZMod 2) else 0) =
      (if c (x j) = true then 1 else 0) + (if j = j₀ then 1 else 0) := by
    intro j
    by_cases hj : j = j₀
    · have hne := hc _ _ (h2 j ((hx j).2 hj))
      rw [if_pos hj]
      have hyx : c (y j) = !c (x j) := by
        revert hne; cases c (x j) <;> cases c (y j) <;> decide
      rw [hyx]
      cases c (x j) <;> decide
    · have : x j = y j := by
        by_contra hne; exact hj ((hx j).1 hne)
      rw [if_neg hj, this, add_zero]
  unfold parity
  rw [sum_congr rfl (fun j _ => key j), sum_add_distrib, sum_ite_eq']
  simp

/-- **Odd moments vanish for bipartite move graphs**, for any legality predicate. -/
theorem trace_adjMat_pow_odd {n k : ℕ} (Leg : (Fin n → Q) → Prop) [DecidablePred Leg]
    (c : Q → Bool) (hc : ∀ a b, H a b → c a ≠ c b) (hk : Odd k) :
    Matrix.trace (adjMat H Leg ^ k) = 0 :=
  trace_relMat_pow_odd _ (fun x => parity c x.1)
    (fun x y h => parity_step H c hc x.1 y.1 h.1 h.2) hk

theorem chain_odd_moment_eq_zero {k : ℕ} (c : Q → Bool) (hc : ∀ a b, H a b → c a ≠ c b)
    (hk : Odd k) (n : ℕ) : Matrix.trace (chainMat R H n ^ k) = 0 :=
  trace_adjMat_pow_odd H _ c hc hk

theorem ring_odd_moment_eq_zero {k : ℕ} (c : Q → Bool) (hc : ∀ a b, H a b → c a ≠ c b)
    (hk : Odd k) (n : ℕ) : Matrix.trace (ringMat R H n ^ k) = 0 :=
  trace_adjMat_pow_odd H _ c hc hk

end APEX.Transfer.Universal

