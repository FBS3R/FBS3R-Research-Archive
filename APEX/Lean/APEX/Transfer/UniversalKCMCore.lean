import APEX.Transfer.UniversalCore

/-!
# Kinetically constrained automata: the transfer induction (core algebra)

Data as in `UniversalCore` (`Q` finite, legality `R`, move relation `H`), plus a
neighbour-dependent kinetic rule `C : Option Q → Q → Q → Option Q → Prop`:
`C l a b r` says that a site with left neighbour `l` and right neighbour `r` (`none` = no
neighbour, i.e. a boundary) may move from `a` to `b`.

`KOk H C l β r` : every change of the trajectory `β` is an `H`-move allowed by `C` given the
neighbour trajectories `l`, `r : Fin k → Option Q` at that time.

`kg w n μ β F` : transfer recursion whose state is (left-neighbour trajectory `μ` of the last
site, last trajectory `β`); the kinetic condition of a site is checked when its right neighbour
is appended.  `UniversalKCM` proves it counts arrays.

**Main results.**
* `kgood_act` : for non-constant `β`, `(∑ₙ kg w n μ β F zⁿ) · det(1 - z T0)^(|F|/2)` is a
  polynomial;
* `kgood_all` : for every `μ, β` (`k ≥ 1`), `(∑ₙ kg w n μ β univ zⁿ) · det(1 - z T0)^(⌊k/2⌋+1)`
  is a polynomial.
The denominator is the same `det (1 - z T0)` (`T0` = 0/1 matrix of `R`) as for
`UniversalCore`: the constant trajectories again satisfy the linear system `U (1 - z T0) = z b`.
-/

namespace APEX.Transfer.Universal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset PowerSeries
open scoped Matrix

variable {Q : Type*} [Fintype Q] [DecidableEq Q]
variable (R H : Q → Q → Prop) [DecidableRel R] [DecidableRel H]
variable (C : Option Q → Q → Q → Option Q → Prop) [∀ l a b r, Decidable (C l a b r)]
variable {k : ℕ}

/-- Neighbour trajectories (`none` = boundary). -/
abbrev OTraj (Q : Type*) (k : ℕ) := Fin k → Option Q

/-- A real neighbour. -/
def lift (β : Traj Q k) : OTraj Q k := fun t => some (β t)

/-- No neighbour (boundary). -/
def bnd : OTraj Q k := fun _ => none

/-- Kinetic admissibility of a trajectory given its neighbour trajectories. -/
def KOk (l : OTraj Q k) (β : Traj Q k) (r : OTraj Q k) : Prop :=
  ∀ t, β (finRotate k t) ≠ β t →
    H (β t) (β (finRotate k t)) ∧ C (l t) (β t) (β (finRotate k t)) (r t)

instance (l : OTraj Q k) (β : Traj Q k) (r : OTraj Q k) : Decidable (KOk H C l β r) := by
  unfold KOk; infer_instance

lemma kok_cst (l : OTraj Q k) (q : Q) (r : OTraj Q k) : KOk H C l (cst q) r :=
  fun t h => absurd rfl h

/-- Transfer recursion of the kinetically constrained automaton. -/
def kg (w : OTraj Q k → Traj Q k → ℤ) : ℕ → OTraj Q k → Traj Q k → Finset (Fin k) → ℤ
  | 0, _, _, _ => 0
  | n + 1, μ, β', F' =>
    if flips β' ⊆ F' then
      (if n = 0 ∧ F' \ flips β' = ∅ then w μ β' else 0) +
        ∑ β : Traj Q k, (if μ = lift β ∧ Compat R β β' then
          ∑ ν : OTraj Q k, (if KOk H C ν β (lift β') then kg w n ν β (F' \ flips β') else 0)
          else 0)
    else 0

/-- Generating series of `kg`. -/
noncomputable def KG (w : OTraj Q k → Traj Q k → ℤ) (μ : OTraj Q k) (β : Traj Q k)
    (F : Finset (Fin k)) : PowerSeries ℤ :=
  PowerSeries.mk (fun n => kg R H C w n μ β F)

lemma KG_rec (w : OTraj Q k → Traj Q k → ℤ) (μ : OTraj Q k) (β' : Traj Q k)
    (F' : Finset (Fin k)) :
    KG R H C w μ β' F' = X * (if flips β' ⊆ F' then
      PowerSeries.C (if F' \ flips β' = ∅ then w μ β' else 0) +
        ∑ β : Traj Q k, (if μ = lift β ∧ Compat R β β' then
          ∑ ν : OTraj Q k, (if KOk H C ν β (lift β') then KG R H C w ν β (F' \ flips β') else 0)
          else 0)
      else 0) := by
  ext n
  cases n with
  | zero => rw [coeff_zero_X_mul]; simp [KG, kg]
  | succ n =>
    rw [coeff_succ_X_mul]
    by_cases h : flips β' ⊆ F'
    · rw [if_pos h]
      simp only [KG, kg, if_pos h, coeff_mk, map_add, map_sum, coeff_C]
      congr 1
      · by_cases hn : n = 0
        · simp [hn]
        · simp [hn]
      · refine sum_congr rfl (fun β _ => ?_)
        split_ifs
        · rw [map_sum]
          refine sum_congr rfl (fun ν _ => ?_)
          split_ifs <;> simp
        · simp
    · rw [if_neg h]
      simp [KG, kg, h]

lemma sum_lift_eq (β : Traj Q k) (P : Prop) [Decidable P] (f : PowerSeries ℤ) :
    ∑ μ : OTraj Q k, (if μ = lift β ∧ P then f else 0) = if P then f else 0 := by
  simp_rw [ite_and]
  rw [sum_ite_eq']
  simp

/-- Constant last trajectories: from exponent `e` (non-constant last) to `e + 1`. -/
lemma kgood_cst [NeZero k] (w : OTraj Q k → Traj Q k → ℤ) (F : Finset (Fin k)) {e : ℕ}
    (hact : ∀ (ν : OTraj Q k) (β : Traj Q k), (flips β).Nonempty →
      Good R (KG R H C w ν β F) e) (μ : OTraj Q k) (q : Q) :
    Good R (KG R H C w μ (cst q) F) (e + 1) := by
  set u : Q → Traj Q k → PowerSeries ℤ := fun q β =>
    ∑ ν : OTraj Q k, (if KOk H C ν β (lift (cst q)) then KG R H C w ν β F else 0) with hudef
  set U : Q → PowerSeries ℤ := fun q => ∑ ν : OTraj Q k, KG R H C w ν (cst q) F with hUdef
  have hrec : ∀ μ q, KG R H C w μ (cst q) F = X * (PowerSeries.C
      (if F = ∅ then w μ (cst q) else 0) +
      ∑ β : Traj Q k, (if μ = lift β ∧ Compat R β (cst q) then u q β else 0)) := by
    intro μ q
    rw [KG_rec, if_pos (by simp [flips_cst]), flips_cst, sdiff_empty]
  have hu : ∀ q p, u q (cst p) = U p := by
    intro q p
    simp only [hudef, hUdef]
    refine sum_congr rfl (fun ν _ => if_pos (kok_cst H C _ _ _))
  set b : Q → PowerSeries ℤ := fun q =>
    ∑ μ : OTraj Q k, PowerSeries.C (if F = ∅ then w μ (cst q) else 0) +
      ∑ β ∈ act Q k, (if Compat R β (cst q) then u q β else 0) with hbdef
  have hU : ∀ q, (U ᵥ* Mser R) q = X * b q := by
    intro q
    rw [vecMul_Mser]
    have h1 : U q = X * (b q + ∑ p, (if R p q then U p else 0)) := by
      simp only [hUdef]
      rw [sum_congr rfl (fun μ _ => hrec μ q), ← mul_sum, sum_add_distrib]
      congr 1
      rw [sum_comm]
      simp_rw [sum_lift_eq]
      rw [sum_split (Q := Q) (f := fun β => if Compat R β (cst q) then u q β else 0)]
      simp only [compat_cst, hu, hbdef]
      ring
    rw [h1]
    ring
  have hb : ∀ p, Good R (b p) e := by
    intro p
    refine (Good.sum _ _ (fun μ _ => Good.C _ _)).add
      (Good.sum _ _ (fun β hβ => Good.ite _ (fun _ => ?_)))
    exact Good.sum _ _ (fun ν _ => Good.ite _ (fun _ => hact ν β (mem_filter.1 hβ).2))
  have hUg : ∀ p, Good R (U p) (e + 1) := good_of_vecMul R hU hb
  rw [hrec]
  refine Good.X_mul ((Good.C _ _).add (Good.sum _ _ (fun β _ => Good.ite _ (fun _ => ?_))))
  by_cases h0 : flips β = ∅
  · rw [eq_cst_of_flips_eq_empty h0, hu]
    exact hUg _
  · exact (Good.sum _ _ (fun ν _ => Good.ite _
      (fun _ => hact ν β (nonempty_iff_ne_empty.2 h0)))).lift

/-- **Main induction** for kinetically constrained automata. -/
theorem kgood_act [NeZero k] (w : OTraj Q k → Traj Q k → ℤ) :
    ∀ (c : ℕ) (F : Finset (Fin k)), F.card = c → ∀ (μ : OTraj Q k) (β : Traj Q k),
      (flips β).Nonempty → Good R (KG R H C w μ β F) (F.card / 2) := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
  intro F hc μ β hβ
  rw [KG_rec]
  refine Good.X_mul (Good.ite _ (fun hs => ?_))
  set F₀ := F \ flips β with hF₀
  have h2 := two_le_card_flips hβ
  have hcard : F₀.card + (flips β).card = F.card := by
    rw [hF₀, card_sdiff_of_subset hs]
    have := card_le_card hs
    omega
  have hlt : F₀.card < c := by omega
  have IH : ∀ (ν : OTraj Q k) (β₀ : Traj Q k), (flips β₀).Nonempty →
      Good R (KG R H C w ν β₀ F₀) (F₀.card / 2) :=
    fun ν β₀ hβ₀ => ih F₀.card hlt F₀ rfl ν β₀ hβ₀
  have hall : ∀ (ν : OTraj Q k) (β₀ : Traj Q k), Good R (KG R H C w ν β₀ F₀) (F₀.card / 2 + 1) := by
    intro ν β₀
    by_cases h0 : flips β₀ = ∅
    · rw [eq_cst_of_flips_eq_empty h0]
      exact kgood_cst R H C w F₀ IH _ _
    · exact (IH ν β₀ (nonempty_iff_ne_empty.2 h0)).lift
  have hle : F₀.card / 2 + 1 ≤ F.card / 2 := by omega
  refine Good.mono ?_ hle
  exact (Good.C _ _).add (Good.sum _ _ (fun β₀ _ => Good.ite _ (fun _ =>
    Good.sum _ _ (fun ν _ => Good.ite _ (fun _ => hall ν β₀)))))

/-- For all `μ, β` (`k ≥ 1`): `KG w μ β univ · det(1 - z T0)^(⌊k/2⌋+1)` is a polynomial. -/
theorem kgood_all [NeZero k] (w : OTraj Q k → Traj Q k → ℤ) (μ : OTraj Q k) (β : Traj Q k) :
    Good R (KG R H C w μ β univ) (k / 2 + 1) := by
  have hact : ∀ (ν : OTraj Q k) (β : Traj Q k), (flips β).Nonempty →
      Good R (KG R H C w ν β univ) (k / 2) := by
    intro ν β hβ
    have := kgood_act R H C w _ univ rfl ν β hβ
    simpa using this
  by_cases h0 : flips β = ∅
  · rw [eq_cst_of_flips_eq_empty h0]
    exact kgood_cst R H C w univ hact _ _
  · exact (hact μ β (nonempty_iff_ne_empty.2 h0)).lift

end APEX.Transfer.Universal

