import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-!
# Information side of Landauer's principle (APEX-QI-7)

Landauer's principle says that a logically irreversible step `f` of a computer kept at
temperature `T` dissipates heat `Q ≥ k_B T (H(X) - H(f X))`, where `H` is Shannon entropy
in nats.  The thermodynamic inequality itself is physics input (second law); what we
formalize is the information-theoretic part that makes the bound meaningful:

* `negMulLog_add_le` — `η(x + y) ≤ η x + η y` for `x, y ≥ 0`, `η x = -x log x`.
* `entropy_map_le` — for every map `f` and probability vector `p`,
  `H(f_* p) ≤ H(p)`: deterministic computation never increases entropy, so the
  Landauer heat bound `k_B T (H(p) - H(f_* p))` is never negative.
* `entropy_const` / `erase_uniform` — resetting a register that holds a uniformly
  random value from `N` states to a constant loses exactly `log N` nats
  (`n log 2` for `n` bits): the canonical `k_B T ln 2` per erased bit.
* `entropy_injective` — reversible (injective) steps lose no entropy.

These are classical facts; the contribution is the machine-checked form.
-/

open Real Finset

namespace APEX.Quantum.Landauer

/-- Shannon entropy (nats) of a weight function on a finite set. -/
noncomputable def H {α : Type*} (s : Finset α) (p : α → ℝ) : ℝ := ∑ a ∈ s, negMulLog (p a)

/-- Subadditivity of `η(x) = -x log x` on `[0, ∞)`. -/
theorem negMulLog_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    negMulLog (x + y) ≤ negMulLog x + negMulLog y := by
  simp only [negMulLog, neg_mul, add_mul]
  have h1 : x * log x ≤ x * log (x + y) := by
    rcases hx.eq_or_lt with rfl | hx'
    · simp
    · exact mul_le_mul_of_nonneg_left (log_le_log hx' (by linarith)) hx
  have h2 : y * log y ≤ y * log (x + y) := by
    rcases hy.eq_or_lt with rfl | hy'
    · simp
    · exact mul_le_mul_of_nonneg_left (log_le_log hy' (by linarith)) hy
  linarith

/-- `η(Σ p_i) ≤ Σ η(p_i)` for nonnegative weights. -/
theorem negMulLog_sum_le {ι : Type*} (t : Finset ι) (p : ι → ℝ) (hp : ∀ i ∈ t, 0 ≤ p i) :
    negMulLog (∑ i ∈ t, p i) ≤ ∑ i ∈ t, negMulLog (p i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [sum_insert ha, sum_insert ha]
    have hpa := hp a (mem_insert_self a t)
    have hrest : ∀ i ∈ t, 0 ≤ p i := fun i hi => hp i (mem_insert_of_mem hi)
    calc negMulLog (p a + ∑ i ∈ t, p i)
        ≤ negMulLog (p a) + negMulLog (∑ i ∈ t, p i) :=
          negMulLog_add_le hpa (sum_nonneg hrest)
      _ ≤ negMulLog (p a) + ∑ i ∈ t, negMulLog (p i) := by
          have := ih hrest; linarith

/-- Push-forward of weights along `f`, restricted to the image. -/
def push {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β) (p : α → ℝ) (b : β) : ℝ :=
  ∑ a ∈ s with f a = b, p a

/-- **Data processing for deterministic maps.** `H(f_* p) ≤ H(p)`. -/
theorem entropy_map_le {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β)
    (p : α → ℝ) (hp : ∀ a ∈ s, 0 ≤ p a) :
    H (s.image f) (push s f p) ≤ H s p := by
  unfold H push
  calc ∑ b ∈ s.image f, negMulLog (∑ a ∈ s with f a = b, p a)
      ≤ ∑ b ∈ s.image f, ∑ a ∈ s with f a = b, negMulLog (p a) :=
        sum_le_sum fun b _ => negMulLog_sum_le _ _ fun a ha => hp a (mem_filter.1 ha).1
    _ = ∑ a ∈ s, negMulLog (p a) :=
        sum_fiberwise_of_maps_to (fun a ha => mem_image_of_mem f ha) _

/-- The Landauer heat lower bound `k_B T (H(p) - H(f_* p))` is nonnegative for
every deterministic step, at every temperature `kT ≥ 0`. -/
theorem landauer_bound_nonneg {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β)
    (p : α → ℝ) (hp : ∀ a ∈ s, 0 ≤ p a) {kT : ℝ} (hkT : 0 ≤ kT) :
    0 ≤ kT * (H s p - H (s.image f) (push s f p)) :=
  mul_nonneg hkT (sub_nonneg.2 (entropy_map_le s f p hp))

/-- Reversible steps conserve entropy: for injective `f`, `H(f_* p) = H(p)`. -/
theorem entropy_injective {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β)
    (hf : Function.Injective f) (p : α → ℝ) :
    H (s.image f) (push s f p) = H s p := by
  unfold H push
  rw [sum_image fun a _ b _ h => hf h]
  refine sum_congr rfl fun a ha => ?_
  congr 1
  have : s.filter (fun x => f x = f a) = {a} := by
    ext x
    simp only [mem_filter, mem_singleton, hf.eq_iff]
    constructor
    · rintro ⟨_, rfl⟩; rfl
    · rintro rfl; exact ⟨ha, rfl⟩
  rw [this, sum_singleton]

/-- Uniform distribution on `N` states has entropy `log N`. -/
theorem entropy_uniform {α : Type*} (s : Finset α) (hs : s.Nonempty) :
    H s (fun _ => 1 / (s.card : ℝ)) = log s.card := by
  unfold H
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  rw [sum_const, nsmul_eq_mul, negMulLog, one_div, log_inv]
  field_simp

/-- **Erasure.** Resetting a register holding a uniformly random value from the
nonempty set `s` to a constant `b` maps the uniform distribution to a point mass
(entropy `0`), so the entropy drop is exactly `log |s|` nats. -/
theorem erase_uniform {α β : Type*} [DecidableEq β] (s : Finset α) (hs : s.Nonempty)
    (b : β) :
    H s (fun _ => 1 / (s.card : ℝ)) -
        H (s.image fun _ => b) (push s (fun _ => b) fun _ => 1 / (s.card : ℝ)) =
      log s.card := by
  have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  rw [entropy_uniform s hs, Finset.image_const hs]
  unfold H push
  simp [sum_const, hc]

/-- Erasing `n` uniformly random bits loses exactly `n log 2` nats. -/
theorem erase_bits {β : Type*} [DecidableEq β] (n : ℕ) (b : β) :
    let s : Finset (Fin n → Bool) := Finset.univ
    H s (fun _ => 1 / (s.card : ℝ)) -
        H (s.image fun _ => b) (push s (fun _ => b) fun _ => 1 / (s.card : ℝ)) =
      n * log 2 := by
  intro s
  rw [erase_uniform s Finset.univ_nonempty b]
  simp [s, Finset.card_univ, Fintype.card_bool, Real.log_pow]

end APEX.Quantum.Landauer
