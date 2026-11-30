import APEX.Collatz.Zeckendorf
import APEX.Collatz.StoppingTime
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Factorization.Basic

/-!
# FBS3R-W024 (2025-09-28, *Zeckendorf–φ Bounds for the Collatz Map: Strict Local Theory, Two
Sufficient Reductions, and No-Go Results*)

Audit claim `FBS3R-W024#4` (status OPEN). Original audit text:
«Глобальная сходимость Коллатца при редукциях A′, B′ (условно).»
Statement: *Collatz global convergence follows from either sufficient reduction A′ or B′
(conditional implication).*

Notation: `T n = (3n+1)/2^{ν₂(3n+1)}` (`APEX.Collatz.T`, defined through `oddPart`),
`C` the Collatz map (`APEX.Collatz.C`), `h = fibHeight` the Zeckendorf height
(`F_h ≤ n < F_{h+1}`), `ν₂ m = multiplicity 2 m` (the `2`-adic valuation of `m`).
`Collatz` is the statement `∀ n ≥ 1, ∃ k, C^[k] n = 1`.

## Proved (all unconditional theorems; the Collatz conjecture itself is *not* proved)
* `superstep_drift` (paper Prop. "superstep drift", corrected integrand): for `n ≥ 1`,
  `h(T n) + ν₂(3n+1) ≤ h(3n+1) = h n + 2 + I n ≤ h n + 3`, where `I n ∈ {0,1}` is the exact
  gain-3 indicator `I n = 1 ↔ h(3n+1) = h n + 3` (this replaces the paper's "top-third phase"
  indicator, whose characterisation is the refuted Prop. 2). Hence
  `h(T n) − h n ≤ drift n := 2 + I n − ν₂(3n+1) ≤ 3 − ν₂(3n+1)`.
* `cumulative_drift_ge`, `cumulative_halvings_le` (lean target of the audit):
  along any odd orbit `o_{j+1} = T o_j`,
  `∑_{j<J} drift(o_j) ≥ h(o_J) − h(o_0) ≥ −h(o_0)` and
  `∑_{j<J} ν₂(3 o_j + 1) ≤ 3J + h(o_0)`.
* **Reduction B′** (`ReductionB`, Cesàro form of "every limit measure `μ` of an odd orbit
  avoiding `1` has `Γ(μ) = ∫(2 + I − ν₂(3x+1)) dμ ≤ −η < 0`"; here `Γ(μ_J)` for the empirical
  measures `μ_J`, required eventually):
  `reductionB_implies_collatz : ReductionB → Collatz` (the conditional, EXACT), and in fact
  `reductionB_iff_collatz : ReductionB ↔ Collatz` — B′ is *equivalent* to Collatz (it holds only
  vacuously, as no odd orbit avoiding `1` can have negative linear drift, by
  `cumulative_drift_ge`).
* **Reduction A′** (`ReductionA S ξ ε`: a finite state map `S : ℕ → σ`, `σ` finite, a potential
  `ξ : σ → ℝ`, `ε > 0`, with `h(T n) + ξ(S(T n)) − (h n + ξ(S n)) ≤ −ε` for every odd `n > 1`,
  i.e. the conclusion of the paper's Thm "finite-state Lyapunov certificate"):
  `reductionA_implies_collatz : ReductionA S ξ ε → Collatz` (the conditional, proved by a genuine
  descent argument `descent_reaches_one`), and
  `reductionA_vacuous : ¬ ReductionA S ξ ε` — **A′ is empty**: by APEX-COL-1
  (`APEX.Collatz.no_bounded_height_correction`) no finite-state (hence bounded) correction of
  `h` is non-increasing along all odd steps `n > 1`.
  The paper's literal wording ("for every odd `n`", including `n = 1`) is already false at
  `n = 1` because `T 1 = 1`: `reductionA_literal_false`.
* Bridges: `collatz_of_oddOrbits`, `oddOrbits_of_collatz` (`Collatz` ⇔ every odd `T`-orbit
  reaches `1`).

## Not formalised
The measure-theoretic wording of B′ (weak-∗ limits of empirical measures on the `2`-adic
integers) is replaced by its Cesàro (empirical-average) form; the integrand `ν₂(3x+1)` is
unbounded and discontinuous at `x = −1/3` on `ℤ₂`, so weak-∗ limits do not control its averages
and the measure form is not literally a strengthening/weakening of the formalised one. The
Bellman–Ford step "negative maximal cycle mean ⇒ potential `ξ`" of A′ is not formalised (its
conclusion is impossible anyway, `reductionA_vacuous`).
-/

namespace APEX.Archive.W024

open APEX.Collatz Nat Finset

/-- `2`-adic valuation. -/
noncomputable def ν2 (m : ℕ) : ℕ := multiplicity 2 m

/-! ### Odd part and `2`-adic decomposition -/

theorem decomp {m : ℕ} (hm : m ≠ 0) : m = 2 ^ ν2 m * oddPart m ∧ ¬ 2 ∣ oddPart m := by
  obtain ⟨e, r, hr, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm 2 (by norm_num)
  have hr0 : r ≠ 0 := by rintro rfl; exact hr (dvd_zero _)
  have hv : ν2 (2 ^ e * r) = e := by
    unfold ν2
    rw [Nat.multiplicity_mul (by positivity) hr0, Nat.multiplicity_prime_pow,
      Nat.multiplicity_eq_zero_iff.mpr (Or.inr (Or.inr hr)), add_zero]
  rw [hv, oddPart_two_pow_mul e r hr]
  exact ⟨rfl, hr⟩

theorem T_decomp (n : ℕ) : 3 * n + 1 = 2 ^ ν2 (3 * n + 1) * T n := (decomp (by omega)).1

theorem T_not_dvd (n : ℕ) : ¬ 2 ∣ T n := (decomp (m := 3 * n + 1) (by omega)).2

theorem T_pos (n : ℕ) : 1 ≤ T n := by
  have := T_not_dvd n
  rcases Nat.eq_zero_or_pos (T n) with h | h
  · rw [h] at this; exact absurd (dvd_zero 2) this
  · exact h

theorem T_one : T 1 = 1 := T_eq_of_decomp (k := 2) (by norm_num) (by norm_num)

/-! ### Height and halving -/

theorem fibHeight_two_mul {y : ℕ} (hy : 1 ≤ y) : fibHeight y + 1 ≤ fibHeight (2 * y) := by
  set k := fibHeight (2 * y) with hk
  have hk2 : 2 ≤ k := two_le_fibHeight (by omega)
  have h1 := lt_fib_fibHeight_succ (2 * y)
  have h2 := fib_succ_le_two_mul (k := k) (by omega)
  rw [← hk] at h1
  have hy' : y < fib (k - 1 + 1) := by
    rw [show k - 1 + 1 = k by omega]; omega
  have : fibHeight y ≤ k - 1 := Nat.find_le hy'
  omega

theorem fibHeight_pow_mul (e : ℕ) {y : ℕ} (hy : 1 ≤ y) :
    fibHeight y + e ≤ fibHeight (2 ^ e * y) := by
  induction e with
  | zero => simp
  | succ e ih =>
    have hpos : 1 ≤ 2 ^ e * y := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have := fibHeight_two_mul hpos
    rw [pow_succ, mul_comm (2 ^ e) 2, mul_assoc]
    omega

/-- Exact gain-3 indicator `I n`. -/
def I (n : ℕ) : ℤ := if fibHeight (3 * n + 1) = fibHeight n + 3 then 1 else 0

/-- Corrected one-superstep drift `2 + I n − ν₂(3n+1)`. -/
noncomputable def drift (n : ℕ) : ℤ := 2 + I n - ν2 (3 * n + 1)

theorem I_le_one (n : ℕ) : I n ≤ 1 := by unfold I; split_ifs <;> norm_num

theorem I_nonneg (n : ℕ) : 0 ≤ I n := by unfold I; split_ifs <;> norm_num

theorem fibHeight_three_mul_add_one_eq {n : ℕ} (hn : 1 ≤ n) :
    (fibHeight (3 * n + 1) : ℤ) = fibHeight n + 2 + I n := by
  obtain ⟨l, u⟩ := fibHeight_three_mul_add_one hn
  unfold I
  split_ifs with h
  · rw [h]; push_cast; ring
  · have : fibHeight (3 * n + 1) = fibHeight n + 2 := by omega
    rw [this]; push_cast; ring

/-- **Superstep drift** (corrected): `h(T n) + ν₂(3n+1) ≤ h(3n+1) = h n + 2 + I n`. -/
theorem superstep_drift {n : ℕ} (hn : 1 ≤ n) :
    fibHeight (T n) + ν2 (3 * n + 1) ≤ fibHeight (3 * n + 1) ∧
    (fibHeight (3 * n + 1) : ℤ) = fibHeight n + 2 + I n ∧
    (fibHeight (T n) : ℤ) - fibHeight n ≤ drift n ∧
    drift n ≤ 3 - (ν2 (3 * n + 1) : ℤ) := by
  have h1 : fibHeight (T n) + ν2 (3 * n + 1) ≤ fibHeight (3 * n + 1) := by
    have := fibHeight_pow_mul (ν2 (3 * n + 1)) (T_pos n)
    rw [← T_decomp] at this; exact this
  have h2 := fibHeight_three_mul_add_one_eq hn
  refine ⟨h1, h2, ?_, ?_⟩
  · unfold drift
    have : (fibHeight (T n) : ℤ) + ν2 (3 * n + 1) ≤ fibHeight (3 * n + 1) := by exact_mod_cast h1
    linarith
  · unfold drift; linarith [I_le_one n]

/-! ### Cumulative bounds along odd orbits -/

theorem cumulative_drift_ge (o : ℕ → ℕ) (ho : ∀ j, o (j + 1) = T (o j)) (h0 : 1 ≤ o 0)
    (J : ℕ) : (fibHeight (o J) : ℤ) - fibHeight (o 0) ≤ ∑ j ∈ range J, drift (o j) := by
  have hpos : ∀ j, 1 ≤ o j := by
    intro j; cases j with
    | zero => exact h0
    | succ j => rw [ho]; exact T_pos _
  induction J with
  | zero => simp
  | succ J ih =>
    rw [sum_range_succ]
    have := (superstep_drift (hpos J)).2.2.1
    rw [← ho] at this
    linarith

/-- **Lean target of the audit**: cumulative halvings along an odd orbit. -/
theorem cumulative_halvings_le (o : ℕ → ℕ) (ho : ∀ j, o (j + 1) = T (o j))
    (hodd : ∀ j, Odd (o j)) (J : ℕ) :
    (∑ j ∈ range J, (ν2 (3 * o j + 1) : ℤ)) ≤ 3 * J + fibHeight (o 0) := by
  have h0 : 1 ≤ o 0 := by obtain ⟨k, hk⟩ := hodd 0; omega
  have hc := cumulative_drift_ge o ho h0 J
  have hb : ∑ j ∈ range J, drift (o j) ≤ ∑ j ∈ range J, (3 - (ν2 (3 * o j + 1) : ℤ)) := by
    apply sum_le_sum; intro j _
    unfold drift; linarith [I_le_one (o j)]
  rw [sum_sub_distrib] at hb
  simp only [sum_const, card_range, nsmul_eq_mul] at hb
  have : (0 : ℤ) ≤ fibHeight (o J) := by positivity
  linarith

/-! ### Collatz in `C`-form and in odd-orbit form -/

/-- The Collatz conjecture: every `n ≥ 1` reaches `1` under `C`. -/
def Collatz : Prop := ∀ n, 1 ≤ n → ∃ k, C^[k] n = 1

/-- Every odd `T`-orbit reaches `1`. -/
def OddOrbits : Prop := ∀ n, Odd n → ∃ j, T^[j] n = 1

theorem C_reaches_oddPart : ∀ m, 1 ≤ m → ∃ k, C^[k] m = oddPart m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases h2 : 2 ∣ m
    · obtain ⟨k, hk⟩ := ih (m / 2) (by omega) (by omega)
      refine ⟨k + 1, ?_⟩
      rw [Function.iterate_succ_apply]
      have hC : C m = m / 2 := by unfold C; rw [if_pos (by omega)]
      have hO : oddPart m = oddPart (m / 2) := by
        conv_lhs => rw [oddPart]
        exact dif_pos ⟨by omega, h2⟩
      rw [hC, hk, hO]
    · exact ⟨0, by rw [oddPart_of_odd h2]; rfl⟩

theorem C_reaches_T {n : ℕ} (hn : Odd n) : ∃ k, C^[k] n = T n := by
  have hn2 : n % 2 = 1 := Nat.odd_iff.mp hn
  have hC : C n = 3 * n + 1 := by unfold C; rw [if_neg (by omega)]
  obtain ⟨k, hk⟩ := C_reaches_oddPart (C n) (by omega)
  refine ⟨k + 1, ?_⟩
  rw [Function.iterate_succ_apply, hk, T_eq_oddPart_C hn2]

theorem C_reaches_T_iter {n : ℕ} (hn : Odd n) (j : ℕ) : ∃ k, C^[k] n = T^[j] n := by
  induction j with
  | zero => exact ⟨0, rfl⟩
  | succ j ih =>
    obtain ⟨k, hk⟩ := ih
    have hodd : Odd (T^[j] n) := by
      cases j with
      | zero => simpa using hn
      | succ j =>
        rw [Function.iterate_succ_apply']
        exact Nat.odd_iff.mpr (by have := T_not_dvd (T^[j] n); omega)
    obtain ⟨k', hk'⟩ := C_reaches_T hodd
    refine ⟨k' + k, ?_⟩
    rw [Function.iterate_add_apply, hk, hk', Function.iterate_succ_apply']

theorem collatz_of_oddOrbits (h : OddOrbits) : Collatz := by
  intro n hn
  obtain ⟨k0, hk0⟩ := C_reaches_oddPart n hn
  have hodd : Odd (oddPart n) := Nat.odd_iff.mpr (by have := (decomp (m := n) (by omega)).2; omega)
  obtain ⟨j, hj⟩ := h _ hodd
  obtain ⟨k1, hk1⟩ := C_reaches_T_iter hodd j
  exact ⟨k1 + k0, by rw [Function.iterate_add_apply, hk0, hk1, hj]⟩

theorem oddPart_reaches_of_C : ∀ k m, 1 ≤ m → C^[k] m = 1 → ∃ j, T^[j] (oddPart m) = 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro m hm hk
    by_cases hm1 : m = 1
    · subst hm1; exact ⟨0, by rw [oddPart_of_odd (by norm_num)]; rfl⟩
    · have hk0 : k ≠ 0 := by rintro rfl; exact hm1 hk
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [Function.iterate_succ_apply] at hk
      by_cases h2 : 2 ∣ m
      · have hC : C m = m / 2 := by unfold C; rw [if_pos (by omega)]
        rw [hC] at hk
        obtain ⟨j, hj⟩ := ih k' (by omega) (m / 2) (by omega) hk
        refine ⟨j, ?_⟩
        rw [oddPart, dif_pos ⟨by omega, h2⟩]; exact hj
      · have hC : C m = 3 * m + 1 := by unfold C; rw [if_neg (by omega)]
        rw [hC] at hk
        obtain ⟨j, hj⟩ := ih k' (by omega) (3 * m + 1) (by omega) hk
        refine ⟨j + 1, ?_⟩
        rw [oddPart_of_odd h2, Function.iterate_succ_apply]
        exact hj

theorem oddOrbits_of_collatz (h : Collatz) : OddOrbits := by
  intro n hn
  obtain ⟨k, hk⟩ := h n (by obtain ⟨r, hr⟩ := hn; omega)
  obtain ⟨j, hj⟩ := oddPart_reaches_of_C k n (by obtain ⟨r, hr⟩ := hn; omega) hk
  rw [oddPart_of_odd (by obtain ⟨r, hr⟩ := hn; omega)] at hj
  exact ⟨j, hj⟩

theorem collatz_iff_oddOrbits : Collatz ↔ OddOrbits :=
  ⟨oddOrbits_of_collatz, collatz_of_oddOrbits⟩

/-! ### Reduction B′ -/

/-- **Reduction B′** (Cesàro form): every odd orbit avoiding `1` has eventually uniformly
negative empirical drift `Γ(μ_J) = J⁻¹ ∑_{j<J} (2 + I − ν₂(3o_j+1)) ≤ −η < 0`. -/
def ReductionB : Prop :=
  ∀ n, Odd n → (∀ j, T^[j] n ≠ 1) →
    ∃ η : ℝ, 0 < η ∧ ∃ J₀ : ℕ, ∀ J ≥ J₀, (∑ j ∈ range J, (drift (T^[j] n) : ℝ)) ≤ -η * J

/-- **W024 Thm "negative drift on nontrivial limits"**: B′ implies Collatz. -/
theorem reductionB_implies_collatz (hB : ReductionB) : Collatz := by
  apply collatz_of_oddOrbits
  intro n hn
  by_contra hno
  push Not at hno
  obtain ⟨η, hη, J₀, hJ⟩ := hB n hn hno
  have h0 : 1 ≤ n := by obtain ⟨r, hr⟩ := hn; omega
  obtain ⟨J, hJgt⟩ := exists_nat_gt (max (J₀ : ℝ) ((fibHeight n : ℝ) / η))
  have hJ1 : (J₀ : ℝ) < J := lt_of_le_of_lt (le_max_left _ _) hJgt
  have hJ2 : (fibHeight n : ℝ) / η < J := lt_of_le_of_lt (le_max_right _ _) hJgt
  have hle := hJ J (by exact_mod_cast hJ1.le)
  have hc := cumulative_drift_ge (fun j => T^[j] n)
    (fun j => Function.iterate_succ_apply' T j n) h0 J
  simp only [Function.iterate_zero, id] at hc
  have hc' : ((fibHeight (T^[J] n) : ℤ) : ℝ) - (fibHeight n : ℝ) ≤
      ∑ j ∈ range J, (drift (T^[j] n) : ℝ) := by exact_mod_cast hc
  have hnn : (0 : ℝ) ≤ ((fibHeight (T^[J] n) : ℤ) : ℝ) := by positivity
  rw [div_lt_iff₀ hη] at hJ2
  nlinarith

/-- B′ is in fact *equivalent* to the Collatz conjecture (its hypothesis can only hold
vacuously). -/
theorem reductionB_iff_collatz : ReductionB ↔ Collatz := by
  refine ⟨reductionB_implies_collatz, fun h n hn hno => ?_⟩
  obtain ⟨j, hj⟩ := oddOrbits_of_collatz h n hn
  exact absurd hj (hno j)

/-! ### Reduction A′ -/

/-- **Reduction A′**: a finite-state Lyapunov certificate `h + ξ ∘ S` with uniform decrease
`ε > 0` along every odd step from `n > 1`. -/
def ReductionA {σ : Type*} (S : ℕ → σ) (ξ : σ → ℝ) (ε : ℝ) : Prop :=
  0 < ε ∧ ∀ n, Odd n → 1 < n →
    ((fibHeight (T n) : ℝ) + ξ (S (T n))) - ((fibHeight n : ℝ) + ξ (S n)) ≤ -ε

/-- General descent: a potential bounded below on odd numbers that drops by `ε > 0` along every
odd step from `n > 1` forces every odd orbit to reach `1`. -/
theorem descent_reaches_one (V : ℕ → ℝ) (L ε : ℝ) (hε : 0 < ε) (hL : ∀ n, Odd n → L ≤ V n)
    (hdec : ∀ n, Odd n → 1 < n → V (T n) ≤ V n - ε) : OddOrbits := by
  intro n hn
  by_contra hno
  push Not at hno
  have hodd : ∀ j, Odd (T^[j] n) := by
    intro j; cases j with
    | zero => simpa using hn
    | succ j =>
      rw [Function.iterate_succ_apply']
      exact Nat.odd_iff.mpr (by have := T_not_dvd (T^[j] n); omega)
  have hgt : ∀ j, 1 < T^[j] n := by
    intro j; obtain ⟨r, hr⟩ := hodd j; have := hno j; omega
  have key : ∀ j : ℕ, V (T^[j] n) ≤ V n - j * ε := by
    intro j; induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      have := hdec _ (hodd j) (hgt j)
      push_cast; linarith
  obtain ⟨J, hJ⟩ := exists_nat_gt ((V n - L) / ε)
  have h1 := key J
  have h2 := hL _ (hodd J)
  rw [div_lt_iff₀ hε] at hJ
  linarith

/-- **W024 Thm "finite-state Lyapunov certificate"** (conditional): A′ implies Collatz. -/
theorem reductionA_implies_collatz {σ : Type*} [Fintype σ] (S : ℕ → σ) (ξ : σ → ℝ) (ε : ℝ)
    (hA : ReductionA S ξ ε) : Collatz := by
  apply collatz_of_oddOrbits
  refine descent_reaches_one (fun n => (fibHeight n : ℝ) + ξ (S n)) (-∑ s, |ξ s|) ε hA.1 ?_ ?_
  · intro n _
    have h1 : |ξ (S n)| ≤ ∑ s, |ξ s| :=
      Finset.single_le_sum (f := fun s => |ξ s|) (fun s _ => abs_nonneg _) (Finset.mem_univ _)
    have h2 := neg_abs_le (ξ (S n))
    have h3 : (0 : ℝ) ≤ fibHeight n := by positivity
    linarith
  · intro n hn h1
    have := hA.2 n hn h1
    linarith

/-- **A′ is empty** (APEX-COL-1): no finite-state potential makes `h + ξ ∘ S` decrease. -/
theorem reductionA_vacuous {σ : Type*} [Fintype σ] (S : ℕ → σ) (ξ : σ → ℝ) (ε : ℝ) :
    ¬ ReductionA S ξ ε := by
  rintro ⟨hε, hA⟩
  apply no_bounded_height_correction
  refine ⟨fun n => ⌊ξ (S n)⌋, (∑ s, |⌊ξ s⌋|).toNat, ?_, ?_⟩
  · intro n
    have h1 : |⌊ξ (S n)⌋| ≤ ∑ s, |⌊ξ s⌋| :=
      Finset.single_le_sum (f := fun s => |⌊ξ s⌋|) (fun s _ => abs_nonneg _) (Finset.mem_univ _)
    have h2 : (∑ s, |⌊ξ s⌋|) ≤ ((∑ s, |⌊ξ s⌋|).toNat : ℤ) := Int.self_le_toNat _
    exact h1.trans h2
  · intro n hn h1
    have h := hA n hn h1
    have hle : (fibHeight (T n) : ℝ) + ξ (S (T n)) ≤ (fibHeight n : ℝ) + ξ (S n) := by linarith
    -- take floors: `⌊k + r⌋ = k + ⌊r⌋` for integer `k`
    have hf := Int.floor_le_floor hle
    have e1 : ⌊(fibHeight (T n) : ℝ) + ξ (S (T n))⌋ = (fibHeight (T n) : ℤ) + ⌊ξ (S (T n))⌋ := by
      rw [add_comm, ← Int.cast_natCast, Int.floor_add_intCast, add_comm]
    have e2 : ⌊(fibHeight n : ℝ) + ξ (S n)⌋ = (fibHeight n : ℤ) + ⌊ξ (S n)⌋ := by
      rw [add_comm, ← Int.cast_natCast, Int.floor_add_intCast, add_comm]
    rw [e1, e2] at hf
    exact hf

/-- The paper's literal A′ ("for every odd `n`", including `n = 1`) fails at `n = 1`. -/
theorem reductionA_literal_false {σ : Type*} (S : ℕ → σ) (ξ : σ → ℝ) (ε : ℝ) (hε : 0 < ε) :
    ¬ ∀ n, Odd n →
      ((fibHeight (T n) : ℝ) + ξ (S (T n))) - ((fibHeight n : ℝ) + ξ (S n)) ≤ -ε := by
  intro h
  have := h 1 odd_one
  rw [T_one] at this
  linarith

end APEX.Archive.W024

