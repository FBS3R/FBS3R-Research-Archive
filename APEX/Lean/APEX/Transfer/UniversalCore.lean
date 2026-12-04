import APEX.PXP.Trajectories
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Universal constraint automata: the transfer induction (core algebra)

Data: a finite set `Q` of local states, an arbitrary (not necessarily symmetric) relation
`R : Q → Q → Prop` of allowed nearest-neighbour pairs `(left, right)`, and an arbitrary relation
`H : Q → Q → Prop` of allowed single-site moves `a ↦ b`.

A temporal trajectory of one site over `k` (cyclic) time steps is `β : Fin k → Q`; its flip set
`flips β` is the set of times `t` with `β (t+1) ≠ β t`; it is `Ok` if every change is an
`H`-move; two trajectories are `Compat` if they are `R`-compatible at every time.

`g w n β F` is defined by the transfer recursion (with an initial weight `w` on the first site).
`Walks` files prove it counts arrays of `n` trajectories (weighted by `w` of the first one) with
pairwise disjoint flip sets of union `F`, all `Ok`, neighbours `Compat`, last one `β`.

`T0 R` is the `Q × Q` 0/1 transfer matrix of `R` (= transfer matrix of constant trajectories) and
`Dpol R = det (1 - z • T0) = (T0 R).charpolyRev`.

**Main results.**
* `two_le_card_flips` : a non-constant cyclic trajectory changes at least twice;
* `good_act` : for a non-constant `β`, `(∑ₙ g w n β F zⁿ) · Dpol^(|F|/2)` is a polynomial;
* `good_all` : for every `β`, `(∑ₙ g w n β univ zⁿ) · Dpol^(⌊k/2⌋+1)` is a polynomial (`k ≥ 1`).

The key step (`good_cst`) solves the linear system satisfied by the series of the constant
trajectories with the adjugate of `1 - z T0`: this is where `det (1 - z T0)` enters.
-/

namespace APEX.Transfer.Universal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset PowerSeries
open scoped Matrix

variable {Q : Type*} [Fintype Q] [DecidableEq Q]
variable (R H : Q → Q → Prop) [DecidableRel R] [DecidableRel H]
variable {k : ℕ}

/-- A cyclic temporal trajectory of one site. -/
abbrev Traj (Q : Type*) (k : ℕ) := Fin k → Q

/-- The flip set: times `t` with `β (t+1) ≠ β t` (cyclic time). -/
def flips (β : Traj Q k) : Finset (Fin k) := univ.filter (fun t => β (finRotate k t) ≠ β t)

lemma mem_flips {β : Traj Q k} {t : Fin k} : t ∈ flips β ↔ β (finRotate k t) ≠ β t := by
  simp [flips]

/-- Every change of the trajectory is an allowed local move. -/
def Ok (β : Traj Q k) : Prop := ∀ t, β (finRotate k t) ≠ β t → H (β t) (β (finRotate k t))

/-- Neighbouring trajectories (`β` left of `γ`) are compatible at every time. -/
def Compat (β γ : Traj Q k) : Prop := ∀ t, R (β t) (γ t)

instance (β : Traj Q k) : Decidable (Ok H β) := by unfold Ok; infer_instance
instance : DecidableRel (Compat R (k := k)) := fun _ _ => by unfold Compat; infer_instance

/-- Constant trajectory. -/
def cst (q : Q) : Traj Q k := fun _ => q

lemma flips_cst (q : Q) : flips (cst q : Traj Q k) = ∅ := by simp [flips, cst]

lemma ok_cst (q : Q) : Ok H (cst q : Traj Q k) := fun t h => absurd rfl h

lemma compat_cst [NeZero k] (p q : Q) : Compat R (cst p : Traj Q k) (cst q) ↔ R p q :=
  ⟨fun h => h 0, fun h _ => h⟩

lemma cst_injective [NeZero k] : Function.Injective (cst : Q → Traj Q k) :=
  fun p q h => congrFun h 0

lemma eq_cst_of_flips_eq_empty [NeZero k] {β : Traj Q k} (h : flips β = ∅) :
    β = cst (β 0) := by
  have hrot : ∀ t, β (finRotate k t) = β t := by
    intro t
    by_contra hc
    have : t ∈ flips β := mem_flips.2 hc
    simp [h] at this
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by have := NeZero.ne k; omega⟩
  have hv : ∀ j : ℕ, ∀ hj : j < n + 1, β ⟨j, hj⟩ = β 0 := by
    intro j
    induction j with
    | zero => intro _; exact congrArg β (Fin.ext (by simp))
    | succ j ih =>
      intro hj
      have e := finRotate_of_lt (n := n) (k := j) (by omega)
      rw [← ih (by omega), ← hrot ⟨j, by omega⟩, e]
  funext u
  exact hv u.val u.isLt

/-- A non-constant cyclic trajectory changes at least twice (reduction to the Boolean
indicator of one value, whose flip number is even). -/
lemma two_le_card_flips {β : Traj Q k} (h : (flips β).Nonempty) : 2 ≤ (flips β).card := by
  obtain ⟨t, ht⟩ := h
  set γ : APEX.PXP.Traj k := fun s => decide (β s = β t) with hγ
  have hsub : APEX.PXP.flips γ ⊆ flips β := by
    intro s hs
    rw [APEX.PXP.mem_flips] at hs
    rw [mem_flips]
    intro e
    apply hs
    simp only [hγ, e]
  have htγ : t ∈ APEX.PXP.flips γ := by
    rw [APEX.PXP.mem_flips]
    rw [mem_flips] at ht
    simpa [hγ] using ht
  have := APEX.PXP.two_le_card_flips ⟨t, htγ⟩
  exact this.trans (card_le_card hsub)

/-- Non-constant trajectories. -/
def act (Q : Type*) [Fintype Q] [DecidableEq Q] (k : ℕ) : Finset (Traj Q k) :=
  univ.filter (fun β : Traj Q k => (flips β).Nonempty)

lemma sum_split [NeZero k] {M : Type*} [AddCommMonoid M] (f : Traj Q k → M) :
    ∑ β, f β = ∑ q, f (cst q) + ∑ β ∈ act Q k, f β := by
  rw [← sum_filter_add_sum_filter_not univ (fun β : Traj Q k => flips β = ∅)]
  congr 1
  · have : univ.filter (fun β : Traj Q k => flips β = ∅) =
        univ.map ⟨cst, cst_injective⟩ := by
      ext β
      simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
      constructor
      · intro h; exact ⟨β 0, (eq_cst_of_flips_eq_empty h).symm⟩
      · rintro ⟨q, rfl⟩; exact flips_cst q
    rw [this, sum_map]
    rfl
  · refine sum_congr ?_ (fun _ _ => rfl)
    ext β; simp [act, nonempty_iff_ne_empty]

/-! ### The transfer recursion -/

/-- Transfer recursion with initial weight `w` (on the first site). -/
def g (w : Traj Q k → ℤ) : ℕ → Traj Q k → Finset (Fin k) → ℤ
  | 0, _, _ => 0
  | n + 1, β', F' =>
    if flips β' ⊆ F' ∧ Ok H β' then
      (if n = 0 ∧ F' \ flips β' = ∅ then w β' else 0) +
        ∑ β : Traj Q k, (if Compat R β β' then g w n β (F' \ flips β') else 0)
    else 0

/-- Generating series of `g`. -/
noncomputable def G (w : Traj Q k → ℤ) (β : Traj Q k) (F : Finset (Fin k)) : PowerSeries ℤ :=
  PowerSeries.mk (fun n => g R H w n β F)

lemma G_rec (w : Traj Q k → ℤ) (β' : Traj Q k) (F' : Finset (Fin k)) :
    G R H w β' F' = X * (if flips β' ⊆ F' ∧ Ok H β' then
      C (if F' \ flips β' = ∅ then w β' else 0) +
        ∑ β : Traj Q k, (if Compat R β β' then G R H w β (F' \ flips β') else 0)
      else 0) := by
  ext n
  cases n with
  | zero => rw [coeff_zero_X_mul]; simp [G, g]
  | succ n =>
    rw [coeff_succ_X_mul]
    by_cases h : flips β' ⊆ F' ∧ Ok H β'
    · rw [if_pos h]
      simp only [G, g, if_pos h, coeff_mk, map_add, map_sum, coeff_C]
      congr 1
      · by_cases hn : n = 0
        · simp [hn]
        · simp [hn]
      · refine sum_congr rfl (fun β _ => ?_)
        split_ifs <;> simp
    · rw [if_neg h]
      simp [G, g, h]

/-! ### The denominator `det (1 - z T0)` and the bookkeeping predicate -/

/-- The 0/1 transfer matrix of the compatibility relation (constant trajectories). -/
def T0 : Matrix Q Q ℤ := Matrix.of fun p q => if R p q then 1 else 0

/-- `Dpol R = det (1 - z • T0 R) ∈ ℤ[z]`. -/
noncomputable def Dpol : Polynomial ℤ := (T0 R).charpolyRev

lemma Dpol_eq : Dpol R = (1 - (Polynomial.X : Polynomial ℤ) • (T0 R).map Polynomial.C).det := rfl

/-- `Good S e` : `S · Dpol^e` is a polynomial. -/
def Good (S : PowerSeries ℤ) (e : ℕ) : Prop :=
  ∃ p : Polynomial ℤ, S * (Dpol R : PowerSeries ℤ) ^ e = (p : PowerSeries ℤ)

variable {R}

lemma Good.zero (e : ℕ) : Good R 0 e := ⟨0, by simp⟩

lemma Good.add {S S' : PowerSeries ℤ} {e : ℕ} (h : Good R S e) (h' : Good R S' e) :
    Good R (S + S') e := by
  obtain ⟨p, hS⟩ := h
  obtain ⟨p', hS'⟩ := h'
  exact ⟨p + p', by rw [add_mul, hS, hS', Polynomial.coe_add]⟩

lemma Good.sum {ι : Type*} (s : Finset ι) (S : ι → PowerSeries ℤ) {e : ℕ}
    (h : ∀ i ∈ s, Good R (S i) e) : Good R (∑ i ∈ s, S i) e := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Good.zero (R := R) e
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih (fun i hi => h i (mem_insert_of_mem hi)))

lemma Good.lift {S : PowerSeries ℤ} {e : ℕ} (h : Good R S e) : Good R S (e + 1) := by
  obtain ⟨p, hS⟩ := h
  exact ⟨p * Dpol R, by rw [pow_succ, ← mul_assoc, hS, Polynomial.coe_mul]⟩

lemma Good.mono {S : PowerSeries ℤ} {e e' : ℕ} (h : Good R S e) (he : e ≤ e') : Good R S e' := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le he
  induction j with
  | zero => simpa using h
  | succ j ih => exact (ih (by omega)).lift

lemma Good.X_mul {S : PowerSeries ℤ} {e : ℕ} (h : Good R S e) : Good R (X * S) e := by
  obtain ⟨p, hS⟩ := h
  exact ⟨Polynomial.X * p, by rw [mul_assoc, hS, Polynomial.coe_mul, Polynomial.coe_X]⟩

lemma Good.C (c : ℤ) (e : ℕ) : Good R (C c) e :=
  ⟨Polynomial.C c * Dpol R ^ e, by rw [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_C]⟩

lemma Good.ite {S : PowerSeries ℤ} {e : ℕ} (P : Prop) [Decidable P] (h : P → Good R S e) :
    Good R (if P then S else 0) e := by
  split_ifs with hp
  · exact h hp
  · exact Good.zero e

variable (R)

/-- `φ : ℤ[z] → ℤ⟦z⟧`. -/
noncomputable abbrev φ : Polynomial ℤ →+* PowerSeries ℤ := Polynomial.coeToPowerSeries.ringHom

/-- `1 - z T0` over `ℤ[z]`. -/
noncomputable def Mpol : Matrix Q Q (Polynomial ℤ) :=
  1 - (Polynomial.X : Polynomial ℤ) • (T0 R).map Polynomial.C

/-- `1 - z T0` over `ℤ⟦z⟧`. -/
noncomputable def Mser : Matrix Q Q (PowerSeries ℤ) := (φ).mapMatrix (Mpol R)

lemma det_Mser : (Mser R).det = (Dpol R : PowerSeries ℤ) := by
  rw [Mser, ← RingHom.map_det]
  rfl

lemma vecMul_Mser (v : Q → PowerSeries ℤ) (q : Q) :
    (v ᵥ* Mser R) q = v q - X * ∑ p, (if R p q then v p else 0) := by
  simp only [Matrix.vecMul, dotProduct, Mser, Mpol, RingHom.mapMatrix_apply, Matrix.map_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, T0, Matrix.of_apply, map_sub,
    smul_eq_mul, map_mul, mul_sub, sum_sub_distrib]
  congr 1
  · rw [sum_eq_single q]
    · simp
    · intro p _ hp; simp [hp]
    · simp
  · rw [mul_sum]
    refine sum_congr rfl (fun p _ => ?_)
    split_ifs <;> simp [Polynomial.coeToPowerSeries.ringHom_apply] <;> ring

/-- Solving the constant-trajectory system with the adjugate: if `v · (1 - z T0) = X b` with
every `b p` good at exponent `e`, every `v q` is good at exponent `e + 1`. -/
lemma good_of_vecMul {v b : Q → PowerSeries ℤ} {e : ℕ} (hv : ∀ q, (v ᵥ* Mser R) q = X * b q)
    (hb : ∀ p, Good R (b p) e) (q : Q) : Good R (v q) (e + 1) := by
  have key : (v ᵥ* Mser R) ᵥ* (Mser R).adjugate = (Mser R).det • v := by
    rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one]
  have hu : v ᵥ* Mser R = fun p => X * b p := funext hv
  have hq := congrFun key q
  rw [Pi.smul_apply, smul_eq_mul, det_Mser, hu] at hq
  have hadj : (Mser R).adjugate = (φ).mapMatrix (Mpol R).adjugate := by
    rw [Mser, RingHom.map_adjugate]
  rw [hadj] at hq
  choose P hP using hb
  refine ⟨∑ p, Polynomial.X * P p * Matrix.adjugate (Mpol R) p q, ?_⟩
  rw [show v q * (Dpol R : PowerSeries ℤ) ^ (e + 1) =
    (Dpol R : PowerSeries ℤ) ^ e * ((Dpol R : PowerSeries ℤ) * v q) by ring, ← hq]
  simp only [Matrix.vecMul, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, mul_sum]
  change _ = φ (∑ p, Polynomial.X * P p * Matrix.adjugate (Mpol R) p q)
  rw [map_sum]
  refine sum_congr rfl (fun p _ => ?_)
  rw [map_mul, map_mul]
  simp only [Polynomial.coeToPowerSeries.ringHom_apply]
  rw [← hP p, Polynomial.coe_X]
  ring

/-- Constant trajectories: from goodness of all non-constant ones at exponent `e` to goodness
at exponent `e + 1`. -/
lemma good_cst [NeZero k] (w : Traj Q k → ℤ) (F : Finset (Fin k)) {e : ℕ}
    (hact : ∀ β : Traj Q k, (flips β).Nonempty → Good R (G R H w β F) e) (q : Q) :
    Good R (G R H w (cst q) F) (e + 1) := by
  set v : Q → PowerSeries ℤ := fun q => G R H w (cst q) F with hvdef
  set b : Q → PowerSeries ℤ := fun q => C (if F = ∅ then w (cst q) else 0) +
    ∑ β ∈ act Q k, (if Compat R β (cst q) then G R H w β F else 0) with hbdef
  have hv : ∀ q, (v ᵥ* Mser R) q = X * b q := by
    intro q
    rw [vecMul_Mser]
    have h := G_rec R H w (cst q) F
    rw [if_pos ⟨by simp [flips_cst], ok_cst H q⟩, flips_cst, sdiff_empty, sum_split] at h
    simp only [compat_cst] at h
    simp only [hvdef, hbdef, h]
    ring
  have hb : ∀ p, Good R (b p) e := by
    intro p
    refine (Good.C _ _).add (Good.sum _ _ (fun β hβ => Good.ite _ (fun _ => hact β ?_)))
    exact (mem_filter.1 hβ).2
  exact good_of_vecMul R hv hb q

/-- **Main induction**: for a non-constant `β`, `G w β F · Dpol^(|F|/2)` is a polynomial. -/
theorem good_act [NeZero k] (w : Traj Q k → ℤ) :
    ∀ (c : ℕ) (F : Finset (Fin k)), F.card = c → ∀ β : Traj Q k, (flips β).Nonempty →
      Good R (G R H w β F) (F.card / 2) := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
  intro F hc β hβ
  rw [G_rec]
  refine Good.X_mul (Good.ite _ (fun hs => ?_))
  set F₀ := F \ flips β with hF₀
  have h2 := two_le_card_flips hβ
  have hcard : F₀.card + (flips β).card = F.card := by
    rw [hF₀, card_sdiff_of_subset hs.1]
    have := card_le_card hs.1
    omega
  have hlt : F₀.card < c := by omega
  have IH : ∀ β₀ : Traj Q k, (flips β₀).Nonempty → Good R (G R H w β₀ F₀) (F₀.card / 2) :=
    fun β₀ hβ₀ => ih F₀.card hlt F₀ rfl β₀ hβ₀
  have hall : ∀ β₀ : Traj Q k, Good R (G R H w β₀ F₀) (F₀.card / 2 + 1) := by
    intro β₀
    by_cases h0 : flips β₀ = ∅
    · rw [eq_cst_of_flips_eq_empty h0]
      exact good_cst R H w F₀ IH _
    · exact (IH β₀ (nonempty_iff_ne_empty.2 h0)).lift
  have hle : F₀.card / 2 + 1 ≤ F.card / 2 := by omega
  refine Good.mono ?_ hle
  exact (Good.C _ _).add (Good.sum _ _ (fun β₀ _ => Good.ite _ (fun _ => hall β₀)))

/-- For every trajectory `β` (`k ≥ 1`), `G w β univ · Dpol^(⌊k/2⌋+1)` is a polynomial. -/
theorem good_all [NeZero k] (w : Traj Q k → ℤ) (β : Traj Q k) :
    Good R (G R H w β univ) (k / 2 + 1) := by
  have hact : ∀ β : Traj Q k, (flips β).Nonempty → Good R (G R H w β univ) (k / 2) := by
    intro β hβ
    have := good_act R H w _ univ rfl β hβ
    simpa using this
  by_cases h0 : flips β = ∅
  · rw [eq_cst_of_flips_eq_empty h0]
    exact good_cst R H w univ hact _
  · exact (hact β (nonempty_iff_ne_empty.2 h0)).lift

end APEX.Transfer.Universal

