import APEX.Collatz.Zeckendorf
import Mathlib.Data.Fintype.Basic

/-!
# Collatz preprint (Preece–Batenin, 2025-09-28, "Zeckendorf–φ Bounds for the Collatz Map"):
# status of Reduction A′ and a correct conditional theorem

The preprint itself claims no proof of the Collatz conjecture.  Its local lemmas are already
kernel-checked (`FBS3R.Collatz.*`, `APEX.Collatz.fibHeight_three_mul_add_one`), and the
"refined odd-step" proposition is refuted at `n = 11` (`FBS3R.Collatz.refined_odd_step_counterexample`).

New here:
* `reductionA_impossible`: Reduction A′ (Theorem "Finite-state Lyapunov certificate") can never
  be established.  For any finite state space `σ`, any state map `S : ℕ → σ` and any potential
  `ξ : σ → ℤ`, the inequality `h(T n) + ξ(S(T n)) ≤ h(n) + ξ(S n)` fails for some odd `n > 1`,
  even without the strict margin `ε`.  (Mersenne orbits `2^(L+1)-1` grow by the factor `(3/2)^L`
  while a finite-valued `ξ` is bounded; `APEX.Collatz.no_bounded_height_correction`.)
* `reductionA_vacuous_at_one`: as literally stated ("for every odd `n`"), the conclusion of the
  certificate already fails at the fixed point `n = 1` whenever `ε > 0`.
* `descent_implies_reaches_one`: the correct conditional statement — if some `ℕ`-valued
  potential strictly decreases along the Syracuse map `T` at every odd `n > 1`, then every odd
  orbit reaches `1`.  The open part is the existence of such a potential.
-/

namespace APEX.ClassicAudit.CollatzReductions

open APEX.Collatz

/-- **Reduction A′ is impossible** (no finite-state height correction, even non-strict). -/
theorem reductionA_impossible {σ : Type*} [Fintype σ] (S : ℕ → σ) (ξ : σ → ℤ) :
    ¬ ∀ n, Odd n → 1 < n →
      (fibHeight (T n) : ℤ) + ξ (S (T n)) ≤ fibHeight n + ξ (S n) := by
  intro h
  apply no_bounded_height_correction
  classical
  by_cases hne : Nonempty σ
  · obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ s, |ξ s| ≤ B := by
      refine ⟨(Finset.univ.sup fun s => (ξ s).natAbs), fun s => ?_⟩
      have : (ξ s).natAbs ≤ Finset.univ.sup fun s => (ξ s).natAbs :=
        Finset.le_sup (f := fun s => (ξ s).natAbs) (Finset.mem_univ s)
      rw [Int.abs_eq_natAbs]; exact_mod_cast this
    exact ⟨fun n => ξ (S n), B, fun n => hB _, h⟩
  · exact absurd ⟨S 0⟩ hne

/-- The literal statement "for every odd `n`" with a margin `ε > 0` fails at `n = 1`, since
`T 1 = 1`. -/
theorem reductionA_vacuous_at_one {σ : Type*} (S : ℕ → σ) (ξ : σ → ℤ) {ε : ℤ} (hε : 0 < ε) :
    ¬ ∀ n, Odd n → (fibHeight (T n) : ℤ) + ξ (S (T n)) ≤ fibHeight n + ξ (S n) - ε := by
  intro h
  have hT : T 1 = 1 := T_eq_of_decomp (k := 2) (by norm_num) (by norm_num)
  have := h 1 odd_one
  rw [hT] at this
  omega

lemma oddPart_odd : ∀ m : ℕ, m ≠ 0 → Odd (oddPart m) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases h2 : 2 ∣ m
    · rw [oddPart, dif_pos ⟨hm, h2⟩]
      exact ih (m / 2) (by omega) (by omega)
    · rw [oddPart_of_odd h2]
      exact Nat.odd_iff.mpr (by omega)

lemma T_odd (n : ℕ) : Odd (T n) := oddPart_odd _ (by omega)

/-- **Correct conditional theorem.** A natural-number potential that strictly decreases along
the Syracuse map at every odd `n > 1` forces every odd orbit to reach `1`. -/
theorem descent_implies_reaches_one (V : ℕ → ℕ)
    (hV : ∀ n, Odd n → 1 < n → V (T n) < V n) :
    ∀ n, Odd n → ∃ k, T^[k] n = 1 := by
  suffices H : ∀ v n, V n = v → Odd n → ∃ k, T^[k] n = 1 from fun n hn => H _ n rfl hn
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro n hv hn
    by_cases h1 : n = 1
    · exact ⟨0, by simp [h1]⟩
    · have hgt : 1 < n := by
        rcases hn with ⟨r, rfl⟩; omega
      obtain ⟨k, hk⟩ := ih (V (T n)) (hv ▸ hV n hn hgt) (T n) rfl (T_odd n)
      exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩

end APEX.ClassicAudit.CollatzReductions
