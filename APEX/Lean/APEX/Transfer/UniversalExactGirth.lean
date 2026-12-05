import APEX.Transfer.Universal
import Mathlib.Data.ZMod.Basic

/-!
# Universal constraint automata: the flip-girth law for the denominator exponent

Setting of `APEX.Transfer.Universal`: finite `Q`, arbitrary relations `R` (allowed neighbour
pairs) and `H` (allowed moves), `T0` the 0/1 matrix of `R`, `D = det(1 − z T0)`.
The existing theorem `chain_rational` gives the exponent `⌊k/2⌋ + 1`; it only uses that a
non-constant cyclic trajectory flips at least twice.

**Flip girth.**  `FlipGirth H k g` says: every non-constant `H`-admissible (`Ok`) cyclic trajectory
of length `k` has at least `g` flips (equivalently: `H` has no closed walk without lazy steps
of length `< g` that fits in `k` time steps).

**Theorem (`chain_rational_girth`, `ring_rational_girth`).**  If `FlipGirth H k g` with `g ≥ 1`,
then `(∑ₙ Tr (chainMat R H n)^k zⁿ) · D^(⌊k/g⌋+1) ∈ ℤ[z]` (same for the ring).

**Grading (`Graded`).**  `H` is `ℤ/g`-graded if there is `h : Q → ZMod g` with
`a ≠ b → H a b → h b = h a + 1` (clock / chiral models: `Q = ℤ/g`, `H a b ↔ b = a+1`).
* `card_flips_cast_eq_zero`: for graded `H`, every `Ok` trajectory has `g ∣ #flips`;
* `flipGirth_of_graded`: graded `H` (`g ≥ 1`) has flip girth `g`; hence `chain_rational_graded`:
  exponent `⌊k/g⌋ + 1`;
* **selection rule** `chain_trace_eq_zero_of_graded`, `ring_trace_eq_zero_of_graded`: for graded
  `H`, `Tr (chainMat R H n)^k = 0` and `Tr (ringMat R H n)^k = 0` for all `n` whenever `g ∤ k`
  (any `R`).  For `g = 2` this is the bipartite odd-moment vanishing of `UniversalParity`.

Numerically (exact arithmetic, see report) the exponent `⌊k/g⌋ + 1` is attained by the
Perron factor whenever `T0` is irreducible and a "fully separated skeleton" exists; this file
proves only the upper bound and the selection rule.
-/

namespace APEX.Transfer.Universal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset PowerSeries

variable {Q : Type*} [Fintype Q] [DecidableEq Q]
variable (R H : Q → Q → Prop) [DecidableRel R] [DecidableRel H]
variable {k : ℕ}

/-- Flip girth `g`: every non-constant admissible cyclic trajectory of length `k` flips at least
`g` times. -/
def FlipGirth (k g : ℕ) : Prop :=
  ∀ β : Traj Q k, Ok H β → (flips β).Nonempty → g ≤ (flips β).card

lemma div_succ_le_of_add {a f c g : ℕ} (hg : 1 ≤ g) (hf : g ≤ f) (h : a + f = c) :
    a / g + 1 ≤ c / g := by
  rw [Nat.le_div_iff_mul_le (by omega), add_mul, one_mul]
  have := Nat.div_mul_le_self a g
  omega

/-- **Main induction with girth `g`**: for a non-constant `β`, `G w β F · D^(|F|/g)` is a
polynomial. -/
theorem good_act_girth [NeZero k] (w : Traj Q k → ℤ) {g : ℕ} (hg : 1 ≤ g)
    (hG : FlipGirth H k g) :
    ∀ (c : ℕ) (F : Finset (Fin k)), F.card = c → ∀ β : Traj Q k, (flips β).Nonempty →
      Good R (G R H w β F) (F.card / g) := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
  intro F hc β hβ
  rw [G_rec]
  refine Good.X_mul (Good.ite _ (fun hs => ?_))
  set F₀ := F \ flips β with hF₀
  have h2 := hG β hs.2 hβ
  have hcard : F₀.card + (flips β).card = F.card := by
    rw [hF₀, card_sdiff_of_subset hs.1]
    have := card_le_card hs.1
    omega
  have hlt : F₀.card < c := by omega
  have IH : ∀ β₀ : Traj Q k, (flips β₀).Nonempty → Good R (G R H w β₀ F₀) (F₀.card / g) :=
    fun β₀ hβ₀ => ih F₀.card hlt F₀ rfl β₀ hβ₀
  have hall : ∀ β₀ : Traj Q k, Good R (G R H w β₀ F₀) (F₀.card / g + 1) := by
    intro β₀
    by_cases h0 : flips β₀ = ∅
    · rw [eq_cst_of_flips_eq_empty h0]
      exact good_cst R H w F₀ IH _
    · exact (IH β₀ (nonempty_iff_ne_empty.2 h0)).lift
  have hle : F₀.card / g + 1 ≤ F.card / g := div_succ_le_of_add hg h2 hcard
  refine Good.mono ?_ hle
  exact (Good.C _ _).add (Good.sum _ _ (fun β₀ _ => Good.ite _ (fun _ => hall β₀)))

theorem good_all_girth [NeZero k] (w : Traj Q k → ℤ) {g : ℕ} (hg : 1 ≤ g)
    (hG : FlipGirth H k g) (β : Traj Q k) :
    Good R (G R H w β univ) (k / g + 1) := by
  have hact : ∀ β : Traj Q k, (flips β).Nonempty → Good R (G R H w β univ) (k / g) := by
    intro β hβ
    have := good_act_girth R H w hg hG _ univ rfl β hβ
    simpa using this
  by_cases h0 : flips β = ∅
  · rw [eq_cst_of_flips_eq_empty h0]
    exact good_cst R H w univ hact _
  · exact (hact β (nonempty_iff_ne_empty.2 h0)).lift

/-- **Girth law, open chain.**  If every non-constant admissible trajectory flips at least
`g ≥ 1` times, the denominator exponent is at most `⌊k/g⌋ + 1`. -/
theorem chain_rational_girth (hk : 1 ≤ k) {g : ℕ} (hg : 1 ≤ g) (hG : FlipGirth H k g) :
    ∃ P : Polynomial ℤ,
      PowerSeries.mk (fun n => Matrix.trace (chainMat R H n ^ k)) *
        (((T0 R).charpolyRev : Polynomial ℤ) : PowerSeries ℤ) ^ (k / g + 1) =
          (P : PowerSeries ℤ) := by
  have : NeZero k := ⟨by omega⟩
  rw [chain_series]
  exact Good.sum _ _ (fun β _ => good_all_girth R H _ hg hG β)

/-- **Girth law, ring.** -/
theorem ring_rational_girth (hk : 1 ≤ k) {g : ℕ} (hg : 1 ≤ g) (hG : FlipGirth H k g) :
    ∃ P : Polynomial ℤ,
      PowerSeries.mk (fun n => Matrix.trace (ringMat R H n ^ k)) *
        (((T0 R).charpolyRev : Polynomial ℤ) : PowerSeries ℤ) ^ (k / g + 1) =
          (P : PowerSeries ℤ) := by
  have : NeZero k := ⟨by omega⟩
  rw [ring_series]
  exact Good.sum _ _ (fun s _ => Good.sum _ _ (fun β _ =>
    Good.ite _ (fun _ => good_all_girth R H _ hg hG β)))

/-! ### `ℤ/g`-graded move relations -/

/-- `H` is `ℤ/g`-graded by `h`: every proper move raises the grade by one. -/
def Graded (g : ℕ) (h : Q → ZMod g) : Prop := ∀ a b, a ≠ b → H a b → h b = h a + 1

/-- For graded `H`, an admissible cyclic trajectory flips a multiple of `g` times. -/
theorem card_flips_cast_eq_zero {g : ℕ} {h : Q → ZMod g} (hgr : Graded H g h) {β : Traj Q k}
    (hok : Ok H β) : ((flips β).card : ZMod g) = 0 := by
  have hsum : ∑ t : Fin k, (h (β (finRotate k t)) - h (β t)) = 0 := by
    rw [sum_sub_distrib, sub_eq_zero]
    exact Equiv.sum_comp (finRotate k) (fun t => h (β t))
  have hterm : ∀ t : Fin k, h (β (finRotate k t)) - h (β t) =
      if t ∈ flips β then 1 else 0 := by
    intro t
    by_cases ht : t ∈ flips β
    · simp only [ht, ↓reduceIte]
      rw [mem_flips] at ht
      rw [hgr _ _ (Ne.symm ht) (hok t ht)]; ring
    · simp only [ht, ↓reduceIte]
      rw [mem_flips, not_not] at ht
      rw [ht, sub_self]
  rw [sum_congr rfl (fun t _ => hterm t), sum_boole] at hsum
  simpa using hsum

theorem dvd_card_flips {g : ℕ} {h : Q → ZMod g} (hgr : Graded H g h) {β : Traj Q k}
    (hok : Ok H β) : g ∣ (flips β).card :=
  (ZMod.natCast_eq_zero_iff _ _).1 (card_flips_cast_eq_zero H hgr hok)

/-- Graded `H` has flip girth `g`. -/
theorem flipGirth_of_graded {g : ℕ} {h : Q → ZMod g} (hgr : Graded H g h) (hg : 1 ≤ g) :
    FlipGirth H k g := by
  intro β hok hne
  exact Nat.le_of_dvd (card_pos.2 hne) (dvd_card_flips H hgr hok)

/-- **Graded exponent law, open chain**: exponent `⌊k/g⌋ + 1`. -/
theorem chain_rational_graded (hk : 1 ≤ k) {g : ℕ} {h : Q → ZMod g} (hgr : Graded H g h)
    (hg : 1 ≤ g) :
    ∃ P : Polynomial ℤ,
      PowerSeries.mk (fun n => Matrix.trace (chainMat R H n ^ k)) *
        (((T0 R).charpolyRev : Polynomial ℤ) : PowerSeries ℤ) ^ (k / g + 1) =
          (P : PowerSeries ℤ) :=
  chain_rational_girth R H hk hg (flipGirth_of_graded H hgr hg)

/-- **Graded exponent law, ring.** -/
theorem ring_rational_graded (hk : 1 ≤ k) {g : ℕ} {h : Q → ZMod g} (hgr : Graded H g h)
    (hg : 1 ≤ g) :
    ∃ P : Polynomial ℤ,
      PowerSeries.mk (fun n => Matrix.trace (ringMat R H n ^ k)) *
        (((T0 R).charpolyRev : Polynomial ℤ) : PowerSeries ℤ) ^ (k / g + 1) =
          (P : PowerSeries ℤ) :=
  ring_rational_girth R H hk hg (flipGirth_of_graded H hgr hg)

/-- The transfer counts only see flip sets of size divisible by `g`. -/
theorem g_ne_zero_cast {g : ℕ} {h : Q → ZMod g} (hgr : Graded H g h) (w : Traj Q k → ℤ) :
    ∀ (n : ℕ) (β : Traj Q k) (F : Finset (Fin k)), Universal.g R H w n β F ≠ 0 →
      (F.card : ZMod g) = 0 := by
  intro n
  induction n with
  | zero => intro β F h0; exact absurd rfl h0
  | succ n ih =>
    intro β F h0
    simp only [Universal.g] at h0
    split_ifs at h0 with hs h1
    · have hF : F = flips β := Subset.antisymm (sdiff_eq_empty_iff_subset.1 h1.2) hs.1
      rw [hF]; exact card_flips_cast_eq_zero H hgr hs.2
    · rw [zero_add] at h0
      obtain ⟨β₀, -, hβ₀⟩ := exists_ne_zero_of_sum_ne_zero h0
      have hβ₀' : Universal.g R H w n β₀ (F \ flips β) ≠ 0 := by
        intro he; apply hβ₀; simp [he]
      have h1 := ih β₀ _ hβ₀'
      have h2 := card_flips_cast_eq_zero H hgr hs.2
      rw [card_sdiff_of_subset hs.1, Nat.cast_sub (card_le_card hs.1), h2, sub_zero] at h1
      exact h1
    · exact absurd rfl h0

/-- **Selection rule, open chain**: for `ℤ/g`-graded moves, `Tr (chainMat R H n)^k = 0` for every
`n` unless `g ∣ k` (for every `R`). -/
theorem chain_trace_eq_zero_of_graded {g : ℕ} {h : Q → ZMod g} (hgr : Graded H g h)
    (hk : ¬ g ∣ k) (n : ℕ) : Matrix.trace (chainMat R H n ^ k) = 0 := by
  have : NeZero k := ⟨by rintro rfl; exact hk (dvd_zero g)⟩
  rw [chain_trace]
  refine sum_eq_zero (fun β _ => ?_)
  by_contra h0
  have := g_ne_zero_cast R H hgr _ n β univ h0
  rw [card_univ, Fintype.card_fin, ZMod.natCast_eq_zero_iff] at this
  exact hk this

/-- **Selection rule, ring.** -/
theorem ring_trace_eq_zero_of_graded {g : ℕ} {h : Q → ZMod g} (hgr : Graded H g h)
    (hk : ¬ g ∣ k) (n : ℕ) : Matrix.trace (ringMat R H n ^ k) = 0 := by
  have : NeZero k := ⟨by rintro rfl; exact hk (dvd_zero g)⟩
  rw [ring_trace]
  refine sum_eq_zero (fun s _ => sum_eq_zero (fun β _ => ?_))
  split_ifs
  · by_contra h0
    have := g_ne_zero_cast R H hgr _ n β univ h0
    rw [card_univ, Fintype.card_fin, ZMod.natCast_eq_zero_iff] at this
    exact hk this
  · rfl

end APEX.Transfer.Universal

