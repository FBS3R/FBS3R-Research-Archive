/-
# PXP chain in a uniform field: rationality of the moment series

Setting: `Γₙ` = Fibonacci cube (legal configurations of the open chain of `n` sites),
`Aₙ` its adjacency matrix (`APEX.PXP.adjMat`), `Nₙ` the diagonal number operator
(`nx s` = number of excited sites), and for a commutative ring `R` and `μ ∈ R`
`Hₙ(μ) = Aₙ + μ Nₙ` (`Hf μ n`), `Mf μ k n = Tr Hₙ(μ)^k`.

## Main results (all `k ≥ 1`, all commutative rings `R`, all `μ ∈ R`)
* `pxp_field_rational`: `(∑ₙ Tr Hₙ(μ)^k zⁿ) · (1 - z - z²)^(k+1) = P_k(z)` with
  `P_k ∈ R[z]` and `deg_z P_k ≤ dz k`, where `dz 1 = 1` and `dz k = 2k + ⌊k/2⌋ - 2` for `k ≥ 2`.
* `pxp_field_rational_universal`: for `R = ℤ[μ]`, `μ = X`: in addition every `z`-coefficient of
  `P_k` has `μ`-degree `≤ k`, i.e. `P_k ∈ ℤ[μ, z]` with `deg_μ ≤ k`, `deg_z ≤ dz k`.

## Method
A closed walk with field events is a pair (walk `c`, labels `ℓ : Fin k → Fin n`): at time `t` the
site `ℓ t` either flips, or nothing changes and `ℓ t` is excited (weight `μ`). Per site this is a
*marked trajectory* `τ = (occupation, marks)`; its label set `lab τ = flips ∪ marks`.
* `trace_pow_eq`: `Tr M^k = ∑_c ∏_t M (c t) (c (t+1))` (any matrix, cyclic walks).
* `Hf_apply`: `H(a,b) = ∑_j hstep j a b` (flip of `j`, or field event on excited `j`).
* `walks_eq_arrays`: weighted labelled walks ↔ admissible arrays of marked trajectories (valid
  marks, pairwise disjoint label sets covering all times, blockade between neighbours), weight
  `∏ μ^{#marks}`.
* `g_succ_eq_wcount`, `arrays_eq_sum_g`: the site-by-site transfer recursion `g` computes them.
* `good_active`, `good_total`: the `Good` induction of `APEX.PXP.Rational` with the alphabet of
  marked trajectories; every active site consumes `≥ 1` label, so the exponent is `k+1`; the
  refined degree `dz` uses that an all-occupied (pure-mark) site has only empty neighbours and that
  a flipping site leaves at least two labels to a flipping neighbour.

## Checked numerically (exact integers, `/tmp/claude-0/pxpfield/field2.py`), not proved
For `k ≤ 7`, `deg_z P_k = dz k` exactly (the bound is attained), the exponent `k+1` is needed
(the `μ^k` part has pole order `k+1`), and only powers `μ^j` with `j ≡ k (mod 2)` occur.

## Not done
Site-dependent fields `μᵢ` / couplings: the transfer recursion uses one site-independent
alphabet weight, so it does not apply as stated (a periodic field would need a block transfer).
-/
import APEX.PXP.Walks
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.BigOperators

namespace APEX.PXP.Field

open Finset PowerSeries APEX.PXP

variable {R : Type*} [CommRing R] (μ : R) {k : ℕ}

/-! ### Marked trajectories -/

/-- A marked trajectory: occupation `τ.1` and diagonal marks `τ.2`. -/
abbrev MT (k : ℕ) := Traj k × Traj k

/-- Times carrying a diagonal (field) event. -/
def marks (τ : MT k) : Finset (Fin k) := univ.filter (fun t => τ.2 t = true)

/-- Labels used by a marked trajectory: its flips and its marks. -/
def lab (τ : MT k) : Finset (Fin k) := flips τ.1 ∪ marks τ

/-- A mark may only sit at a time where the site is excited and does not flip. -/
def Valid (τ : MT k) : Prop := ∀ t, τ.2 t = true → τ.1 t = true ∧ t ∉ flips τ.1

instance (τ : MT k) : Decidable (Valid τ) := by unfold Valid; infer_instance

/-- Weight `μ^{#marks}`. -/
def wt (τ : MT k) : R := μ ^ (marks τ).card

/-- Blockade compatibility only sees occupations. -/
def MC (τ σ : MT k) : Prop := Compat τ.1 σ.1

instance : DecidableRel (MC (k := k)) := fun _ _ => by unfold MC; infer_instance

def z0 : MT k := (zero, zero)
def z1 : MT k := (one, zero)

lemma marks_zero (β : Traj k) : marks (β, zero) = ∅ := by
  ext t; simp [marks, zero]

lemma lab_z0 : lab (z0 : MT k) = ∅ := by simp [lab, z0, flips_zero, marks_zero]
lemma lab_z1 : lab (z1 : MT k) = ∅ := by simp [lab, z1, flips_one, marks_zero]
lemma valid_z0 : Valid (z0 : MT k) := fun t h => by simp [z0, zero] at h
lemma valid_z1 : Valid (z1 : MT k) := fun t h => by simp [z1, zero] at h
lemma wt_z0 : wt μ (z0 : MT k) = 1 := by simp [wt, z0, marks_zero]
lemma wt_z1 : wt μ (z1 : MT k) = 1 := by simp [wt, z1, marks_zero]

lemma z0_ne_z1 [NeZero k] : (z0 : MT k) ≠ z1 := by
  intro h; exact zero_ne_one (congrArg Prod.fst h)

lemma lab_eq_empty_iff [NeZero k] (τ : MT k) : lab τ = ∅ ↔ τ = z0 ∨ τ = z1 := by
  constructor
  · intro h
    have h1 : flips τ.1 = ∅ := Finset.subset_empty.1 (h ▸ Finset.subset_union_left)
    have h2 : marks τ = ∅ := Finset.subset_empty.1 (h ▸ Finset.subset_union_right)
    have hm : τ.2 = zero := by
      funext t
      by_contra hc
      have : t ∈ marks τ := by simp [marks]; simpa [zero] using hc
      rw [h2] at this; simp at this
    rcases flips_eq_empty_iff.1 h1 with h3 | h3
    · left; rw [Prod.ext_iff]; exact ⟨h3, hm⟩
    · right; rw [Prod.ext_iff]; exact ⟨h3, hm⟩
  · rintro (rfl | rfl)
    · exact lab_z0
    · exact lab_z1

lemma filter_lab_empty [NeZero k] : (univ.filter (fun τ : MT k => lab τ = ∅)) = {z0, z1} := by
  ext τ; simp [lab_eq_empty_iff]

/-! ### Transfer recursion -/

def δ (n : ℕ) (F : Finset (Fin k)) : R := if n = 0 ∧ F = ∅ then 1 else 0

/-- Weighted count of admissible arrays of `n` marked trajectories ending in `τ'` whose label
sets partition `F`. -/
def g : ℕ → MT k → Finset (Fin k) → R
  | 0, _, _ => 0
  | n + 1, τ', F' =>
    if Valid τ' ∧ lab τ' ⊆ F' then
      wt μ τ' * (δ n (F' \ lab τ') + ∑ τ : MT k, (if MC τ τ' then g n τ (F' \ lab τ') else 0))
    else 0

noncomputable def G (τ : MT k) (F : Finset (Fin k)) : PowerSeries R :=
  PowerSeries.mk (fun n => g μ n τ F)

noncomputable def E (F : Finset (Fin k)) : PowerSeries R := PowerSeries.mk (fun n => (δ n F : R))

noncomputable def T (F : Finset (Fin k)) : PowerSeries R := ∑ τ : MT k, G μ τ F

noncomputable def A (F : Finset (Fin k)) : PowerSeries R :=
  ∑ τ ∈ univ.filter (fun τ : MT k => (lab τ).Nonempty), G μ τ F

noncomputable def Dp : Polynomial R := 1 - Polynomial.X - Polynomial.X ^ 2
noncomputable def D : PowerSeries R := 1 - X - X ^ 2

lemma coe_Dp : ((Dp : Polynomial R) : PowerSeries R) = D := by
  rw [Dp, Polynomial.coe_sub, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_pow,
    Polynomial.coe_X]; rfl

lemma natDegree_Dp_le : (Dp : Polynomial R).natDegree ≤ 2 := by
  unfold Dp
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · rw [Polynomial.natDegree_one]; omega
    · exact Polynomial.natDegree_X_le.trans (by omega)
  · exact Polynomial.natDegree_X_pow_le 2

lemma E_of_ne {F : Finset (Fin k)} (hF : F ≠ ∅) : E (R := R) F = 0 := by
  ext n; simp [E, δ, hF]

lemma E_empty : E (R := R) (∅ : Finset (Fin k)) = 1 := by
  ext n; cases n <;> simp [E, δ, PowerSeries.coeff_one]

lemma G_rec (τ' : MT k) (F' : Finset (Fin k)) :
    G μ τ' F' = X * (if Valid τ' ∧ lab τ' ⊆ F' then
      wt μ τ' • (E (F' \ lab τ') + ∑ τ : MT k, (if MC τ τ' then G μ τ (F' \ lab τ') else 0))
      else 0) := by
  ext n
  cases n with
  | zero => simp only [G]; split_ifs <;> simp [g]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul]
    by_cases h : Valid τ' ∧ lab τ' ⊆ F'
    · simp only [G, g, h, and_self, if_true, coeff_mk, PowerSeries.coeff_smul, map_add, map_sum, E,
        smul_eq_mul]
      congr 2
      refine Finset.sum_congr rfl (fun τ _ => ?_)
      split_ifs <;> simp
    · simp only [G, g, h, if_false, coeff_mk, map_zero]

lemma G_eq_zero_of_not {τ : MT k} {F : Finset (Fin k)} (h : ¬ (Valid τ ∧ lab τ ⊆ F)) :
    G μ τ F = 0 := by
  rw [G_rec, if_neg h, mul_zero]

lemma G_z0 (F : Finset (Fin k)) : G μ z0 F = X * (E F + T μ F) := by
  rw [G_rec, if_pos ⟨valid_z0, by simp [lab_z0]⟩, lab_z0, sdiff_empty, wt_z0, one_smul]
  congr 2
  refine Finset.sum_congr rfl (fun τ _ => ?_)
  rw [if_pos]
  intro t; simp [z0, zero]

lemma G_occ_zero (m : Traj k) (F : Finset (Fin k)) (hm : m ≠ zero) :
    G μ ((zero : Traj k), m) F = 0 := by
  refine G_eq_zero_of_not μ (fun hh => hm ?_)
  have hv := hh.1
  funext t
  by_contra hc
  have : m t = true := by simpa [zero] using hc
  have := (hv t this).1
  simp [zero] at this

lemma G_z1 [NeZero k] (F : Finset (Fin k)) : G μ z1 F = X * (E F + G μ z0 F) := by
  rw [G_rec, if_pos ⟨valid_z1, by simp [lab_z1]⟩, lab_z1, sdiff_empty, wt_z1, one_smul]
  congr 2
  rw [Finset.sum_eq_single z0]
  · rw [if_pos]; intro t; simp [z0, zero]
  · intro τ _ hτ
    split_ifs with hc
    · have h1 : τ.1 = zero := (compat_one_iff τ.1).1 (by simpa [MC, z1] using hc)
      have h2 : τ.2 ≠ zero := fun h2 => hτ (Prod.ext h1 h2)
      have : τ = ((zero : Traj k), τ.2) := Prod.ext h1 rfl
      rw [this]; exact G_occ_zero μ _ F h2
    · rfl
  · simp

lemma T_split [NeZero k] (F : Finset (Fin k)) : T μ F = G μ z0 F + G μ z1 F + A μ F := by
  unfold T A
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun τ : MT k => lab τ = ∅),
    filter_lab_empty, Finset.sum_pair z0_ne_z1]
  congr 1
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext τ; simp [Finset.nonempty_iff_ne_empty]

lemma T_mul_D [NeZero k] (F : Finset (Fin k)) :
    T μ F * D = A μ F + E F * (2 * X + X ^ 2) := by
  have h1 := G_z0 μ F
  have h2 := G_z1 μ F
  have h3 := T_split μ F
  unfold D
  linear_combination (1 + X) * h1 + h2 + h3

lemma A_empty [NeZero k] : A μ (∅ : Finset (Fin k)) = 0 := by
  unfold A
  refine Finset.sum_eq_zero (fun τ hτ => G_eq_zero_of_not μ ?_)
  simp only [mem_filter] at hτ
  rintro ⟨-, hs⟩
  obtain ⟨t, ht⟩ := hτ.2
  exact absurd (hs ht) (by simp)

/-! ### Degree bookkeeping over `R` -/

def Good (S : PowerSeries R) (e d : ℕ) : Prop :=
  ∃ p : Polynomial R, p.natDegree ≤ d ∧ S * D ^ e = (p : PowerSeries R)

lemma Good.zero (e d : ℕ) : Good (0 : PowerSeries R) e d := ⟨0, by simp, by simp⟩

lemma Good.add {S S' : PowerSeries R} {e d : ℕ} (h : Good S e d) (h' : Good S' e d) :
    Good (S + S') e d := by
  obtain ⟨p, hp, hS⟩ := h
  obtain ⟨p', hp', hS'⟩ := h'
  exact ⟨p + p', (Polynomial.natDegree_add_le _ _).trans (max_le hp hp'), by
    rw [add_mul, hS, hS', Polynomial.coe_add]⟩

lemma Good.sum {ι : Type*} (s : Finset ι) (S : ι → PowerSeries R) {e d : ℕ}
    (h : ∀ i ∈ s, Good (S i) e d) : Good (∑ i ∈ s, S i) e d := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Good.zero (R := R) e d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih (fun i hi => h i (mem_insert_of_mem hi)))

lemma Good.mono {S : PowerSeries R} {e d d' : ℕ} (h : Good S e d) (hd : d ≤ d') : Good S e d' := by
  obtain ⟨p, hp, hS⟩ := h
  exact ⟨p, hp.trans hd, hS⟩

lemma Good.smul {S : PowerSeries R} {e d : ℕ} (h : Good S e d) (r : R) : Good (r • S) e d := by
  obtain ⟨p, hp, hS⟩ := h
  exact ⟨r • p, (Polynomial.natDegree_smul_le _ _).trans hp, by
    rw [smul_mul_assoc, hS, Polynomial.coe_smul]⟩

lemma Good.lift {S : PowerSeries R} {e d : ℕ} (h : Good S e d) : Good S (e + 1) (d + 2) := by
  obtain ⟨p, hp, hS⟩ := h
  exact ⟨p * Dp, (Polynomial.natDegree_mul_le).trans (add_le_add hp natDegree_Dp_le), by
    rw [pow_succ, ← mul_assoc, hS, Polynomial.coe_mul, coe_Dp]⟩

lemma Good.lift_many {S : PowerSeries R} {e d : ℕ} (h : Good S e d) (j : ℕ) :
    Good S (e + j) (d + 2 * j) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have := ih.lift
    rwa [show e + j + 1 = e + (j + 1) by ring, show d + 2 * j + 2 = d + 2 * (j + 1) by ring] at this

lemma Good.X_mul {S : PowerSeries R} {e d : ℕ} (h : Good S e d) : Good (X * S) e (d + 1) := by
  obtain ⟨p, hp, hS⟩ := h
  refine ⟨Polynomial.X * p, ?_, by rw [mul_assoc, hS, Polynomial.coe_mul, Polynomial.coe_X]⟩
  refine (Polynomial.natDegree_mul_le).trans ?_
  have := Polynomial.natDegree_X_le (R := R)
  omega

lemma Good.div {S S' : PowerSeries R} {e d : ℕ} (h : Good S e d) (hS' : S' * D = S) :
    Good S' (e + 1) d := by
  obtain ⟨p, hp, hS⟩ := h
  exact ⟨p, hp, by rw [pow_succ', ← mul_assoc, hS', hS]⟩

/-! ### The main induction -/

lemma G_active [NeZero k] {τ' : MT k} (hτ' : (lab τ').Nonempty) {F' : Finset (Fin k)}
    (hs : Valid τ' ∧ lab τ' ⊆ F') :
    G μ τ' F' = X * (wt μ τ' • (E (F' \ lab τ') + G μ z0 (F' \ lab τ') +
      ∑ τ ∈ univ.filter (fun τ : MT k => (lab τ).Nonempty),
        (if MC τ τ' then G μ τ (F' \ lab τ') else 0))) := by
  rw [G_rec, if_pos hs]
  congr 2
  rw [add_assoc]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not univ (fun τ : MT k => lab τ = ∅),
    filter_lab_empty, Finset.sum_pair z0_ne_z1, if_pos (show MC z0 τ' from fun t => by simp [z0, zero]),
    if_neg, add_zero]
  · congr 1
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext τ; simp [Finset.nonempty_iff_ne_empty]
  · intro hc
    have h1 : τ'.1 = zero := by
      funext t; have := hc t; simp [z1, one] at this; simpa [zero] using this
    have h2 : τ'.2 = zero := by
      funext t
      by_contra hne
      have hm : τ'.2 t = true := by simpa [zero] using hne
      have := (hs.1 t hm).1
      rw [h1] at this; simp [zero] at this
    have : lab τ' = ∅ := by
      have e : τ' = z0 := Prod.ext h1 h2
      rw [e, lab_z0]
    exact (Finset.nonempty_iff_ne_empty.1 hτ') this

/-- The numerator degree bound as a function of the number of labels. -/
def dz (c : ℕ) : ℕ := if c = 1 then 1 else 2 * c + c / 2 - 2

lemma flips_nonempty_of_active {τ : MT k} (hv : Valid τ) (hτ : (lab τ).Nonempty)
    (h1 : τ.1 ≠ one) : (flips τ.1).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hf
  rcases flips_eq_empty_iff.1 hf with h0 | h0
  · -- occupation `zero`: no marks possible, so no labels
    apply (Finset.nonempty_iff_ne_empty.1 hτ)
    ext t
    simp only [lab, hf, Finset.empty_union, marks, mem_filter, mem_univ, true_and,
      Finset.notMem_empty, iff_false]
    intro hm
    have := (hv t hm).1
    rw [h0] at this; simp [zero] at this
  · exact h1 h0

/-- A neighbour of an all-occupied site contributes nothing. -/
lemma sum_eq_zero_of_one [NeZero k] {τ' : MT k} (h1 : τ'.1 = one) (F : Finset (Fin k)) :
    ∑ τ ∈ univ.filter (fun τ : MT k => (lab τ).Nonempty),
      (if MC τ τ' then G μ τ F else 0) = 0 := by
  refine Finset.sum_eq_zero (fun τ hτ => ?_)
  split_ifs with hc
  · have hz : τ.1 = zero := (compat_one_iff τ.1).1 (by rw [← h1]; exact hc)
    by_cases hm : τ.2 = zero
    · have : τ = z0 := Prod.ext hz hm
      rw [this] at hτ; simp [lab_z0] at hτ
    · have : τ = ((zero : Traj k), τ.2) := Prod.ext hz rfl
      rw [this]; exact G_occ_zero μ _ F hm
  · rfl

/-- With a flipping site, a one-label remainder contributes nothing. -/
lemma sum_eq_zero_of_card_one [NeZero k] {τ' : MT k} (h1 : τ'.1 ≠ one) (hz : τ'.1 ≠ zero)
    {F : Finset (Fin k)} (hF : F.card ≤ 1) :
    ∑ τ ∈ univ.filter (fun τ : MT k => (lab τ).Nonempty),
      (if MC τ τ' then G μ τ F else 0) = 0 := by
  refine Finset.sum_eq_zero (fun τ hτ => ?_)
  split_ifs with hc
  · by_cases ho : τ.1 = one
    · exfalso
      have : Compat one τ'.1 := by rw [← ho]; exact hc
      exact hz (by
        funext t; have := this t; simp [one] at this; simpa [zero] using this)
    · refine G_eq_zero_of_not μ (fun ⟨hv, hs⟩ => ?_)
      have hf := flips_nonempty_of_active hv (mem_filter.1 hτ).2 ho
      have h2 := two_le_card_flips hf
      have := Finset.card_le_card ((Finset.subset_union_left).trans hs : flips τ.1 ⊆ F)
      omega
  · rfl

theorem good_active [NeZero k] :
    ∀ (c : ℕ) (F' : Finset (Fin k)), F'.card = c → ∀ τ' : MT k, (lab τ').Nonempty →
      Good (G μ τ' F') c (dz c) := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
  intro F' hc τ' hτ'
  by_cases hs : Valid τ' ∧ lab τ' ⊆ F'
  swap
  · rw [G_eq_zero_of_not μ hs]; exact Good.zero _ _
  set F := F' \ lab τ' with hFdef
  have hcardF : F.card + (lab τ').card = F'.card := by
    rw [hFdef, Finset.card_sdiff_of_subset hs.2]
    have := Finset.card_le_card hs.2
    omega
  have h1 := hτ'.card_pos
  rw [G_active μ hτ' hs]
  by_cases hF0 : F = ∅
  · have hA : ∑ τ ∈ univ.filter (fun τ : MT k => (lab τ).Nonempty),
        (if MC τ τ' then G μ τ F else 0) = 0 := by
      refine Finset.sum_eq_zero (fun τ hτ => ?_)
      rw [hF0, G_eq_zero_of_not μ]
      · simp
      · rintro ⟨-, hsub⟩
        obtain ⟨t, ht⟩ := (mem_filter.1 hτ).2
        exact absurd (hsub ht) (by simp)
    rw [← hFdef, hA, add_zero, hF0, E_empty]
    have hT := T_mul_D μ (k := k) ∅
    rw [A_empty, E_empty] at hT
    have hz := G_z0 μ (k := k) ∅
    rw [E_empty] at hz
    have hgood : Good (X * (wt μ τ' • (1 + G μ z0 (∅ : Finset (Fin k))))) 1 1 := by
      refine ⟨Polynomial.C (wt μ τ') * Polynomial.X, ?_, ?_⟩
      · refine (Polynomial.natDegree_mul_le).trans ?_
        have := Polynomial.natDegree_X_le (R := R)
        simp only [Polynomial.natDegree_C, zero_add]; exact this
      · rw [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X, pow_one, smul_eq_C_mul]
        unfold D at hT ⊢
        linear_combination (C (wt μ τ')) * (X * (1 - X - X ^ 2) * hz + X ^ 2 * hT)
    have := hgood.lift_many (c - 1)
    rw [show 1 + (c - 1) = c by omega] at this
    exact this.mono (by unfold dz; split_ifs <;> omega)
  · have hE : E (R := R) F = 0 := E_of_ne hF0
    rw [← hFdef, hE, zero_add]
    have hFpos : 0 < F.card := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hF0)
    set c0 := F.card with hc0
    have hlt : c0 < c := by omega
    have IH : ∀ τ : MT k, (lab τ).Nonempty → Good (G μ τ F) c0 (dz c0) :=
      fun τ hτ => ih c0 hlt F rfl τ hτ
    have hAgood : Good (A μ F) c0 (dz c0) :=
      Good.sum _ _ (fun τ hτ => IH τ (mem_filter.1 hτ).2)
    have hT := T_mul_D μ F
    rw [hE, zero_mul, add_zero] at hT
    have hTgood : Good (T μ F) (c0 + 1) (dz c0) := hAgood.div hT
    have hz := G_z0 μ F
    rw [hE, zero_add] at hz
    have hzgood : Good (G μ z0 F) (c0 + 1) (dz c0 + 1) := by
      rw [hz]; exact hTgood.X_mul
    by_cases ho : τ'.1 = one
    · -- all-occupied site: only the empty neighbour
      rw [sum_eq_zero_of_one μ ho, add_zero]
      have hS := (hzgood.smul (wt μ τ')).X_mul
      have := hS.lift_many (c - (c0 + 1))
      rw [show c0 + 1 + (c - (c0 + 1)) = c by omega] at this
      exact this.mono (by unfold dz; split_ifs <;> omega)
    · have hzo : τ'.1 ≠ zero := by
        intro h0
        have hf := flips_nonempty_of_active hs.1 hτ' ho
        rw [h0, flips_zero] at hf; simp at hf
      have hf := flips_nonempty_of_active hs.1 hτ' ho
      have h2 := two_le_card_flips hf
      have hlab2 : 2 ≤ (lab τ').card :=
        h2.trans (Finset.card_le_card Finset.subset_union_left)
      by_cases hc01 : c0 = 1
      · rw [sum_eq_zero_of_card_one μ ho hzo (by omega), add_zero]
        have hS := (hzgood.smul (wt μ τ')).X_mul
        have := hS.lift_many (c - (c0 + 1))
        rw [show c0 + 1 + (c - (c0 + 1)) = c by omega] at this
        exact this.mono (by unfold dz; split_ifs <;> omega)
      · have hsum : Good (∑ τ ∈ univ.filter (fun τ : MT k => (lab τ).Nonempty),
            (if MC τ τ' then G μ τ F else 0)) (c0 + 1) (dz c0 + 2) := by
          refine Good.sum _ _ (fun τ hτ => ?_)
          split_ifs
          · exact (IH τ (mem_filter.1 hτ).2).lift
          · exact Good.zero _ _
        have hS := (((hzgood.mono (Nat.le_succ _)).add hsum).smul (wt μ τ')).X_mul
        have := hS.lift_many (c - (c0 + 1))
        rw [show c0 + 1 + (c - (c0 + 1)) = c by omega] at this
        exact this.mono (by unfold dz; split_ifs <;> omega)

/-- `T(univ) · D^(k+1)` is a polynomial of degree `≤ dz k`. -/
theorem good_total (hk : 1 ≤ k) :
    Good (T μ (univ : Finset (Fin k))) (k + 1) (dz k) := by
  have : NeZero k := ⟨by omega⟩
  have hcard : (univ : Finset (Fin k)).card = k := by simp
  have hA : Good (A μ (univ : Finset (Fin k))) k (dz k) := by
    refine Good.sum _ _ (fun τ hτ => ?_)
    exact good_active μ k univ hcard τ (mem_filter.1 hτ).2
  have hT := T_mul_D μ (univ : Finset (Fin k))
  rw [E_of_ne (by simp [Finset.univ_eq_empty_iff]), zero_mul, add_zero] at hT
  exact hA.div hT

/-! ### Weighted path expansion of matrix powers -/

section Paths

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Weighted sum over paths with `k` steps from `i` to `j`. -/
def pathW (Mt : Matrix α α R) (k : ℕ) (i j : α) : R :=
  ∑ w : Fin (k + 1) → α,
    if w 0 = i ∧ w (Fin.last k) = j then ∏ t : Fin k, Mt (w t.castSucc) (w t.succ) else 0

lemma pow_apply_eq_pathW (Mt : Matrix α α R) (k : ℕ) (i j : α) :
    (Mt ^ k) i j = pathW Mt k i j := by
  induction k generalizing j with
  | zero =>
    simp only [pow_zero, pathW]
    rw [Matrix.one_apply, Finset.sum_eq_single (fun _ => i)]
    · by_cases h : i = j
      · subst h; simp
      · simp [h]
    · intro w _ hw
      rw [if_neg]
      rintro ⟨h0, -⟩
      exact hw (funext fun t => by rw [Fin.fin_one_eq_zero t, h0])
    · simp
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih]
    unfold pathW
    have hL : ∑ l : α, (∑ w : Fin (k + 1) → α,
        if w 0 = i ∧ w (Fin.last k) = l then ∏ t : Fin k, Mt (w t.castSucc) (w t.succ) else 0) *
          Mt l j =
        ∑ v : Fin (k + 1) → α, if v 0 = i then
          (∏ t : Fin k, Mt (v t.castSucc) (v t.succ)) * Mt (v (Fin.last k)) j else 0 := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [Finset.sum_eq_single (v (Fin.last k))]
      · by_cases h1 : v 0 = i <;> simp [h1]
      · intro l _ hl
        simp [Ne.symm hl]
      · simp
    rw [hL, sum_snoc (α := α) (n := k + 1), Finset.sum_eq_single j]
    · refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [snoc_zero', Fin.snoc_last]
      simp only [and_true]
      split_ifs
      · rw [Fin.prod_univ_castSucc]
        congr 1
        · refine Finset.prod_congr rfl (fun t _ => ?_)
          rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
        · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
      · rfl
    · intro x _ hx
      refine Finset.sum_eq_zero (fun v _ => ?_)
      rw [Fin.snoc_last, if_neg]
      rintro ⟨-, h⟩
      exact hx h
    · simp

/-- The trace of `Mt^k` is a sum over cyclic closed walks of products of entries. -/
theorem trace_pow_eq (Mt : Matrix α α R) (k : ℕ) [NeZero k] :
    Matrix.trace (Mt ^ k) =
      ∑ c : Fin k → α, ∏ t, Mt (c t) (c (finRotate k t)) := by
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := NeZero.ne k; omega⟩
  unfold Matrix.trace
  simp only [Matrix.diag_apply, pow_apply_eq_pathW, pathW]
  rw [Finset.sum_comm, sum_snoc, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Finset.sum_eq_single (c 0)]
  · rw [Finset.sum_eq_single (c 0)]
    · rw [Fin.snoc_last, snoc_zero']
      simp only [and_self, if_true]
      refine Finset.prod_congr rfl (fun t _ => ?_)
      rw [Fin.snoc_castSucc, rotate_succ_eq]
    · intro i _ hi
      rw [if_neg]
      rintro ⟨h0, -⟩
      rw [snoc_zero'] at h0
      exact hi h0.symm
    · simp
  · intro x _ hx
    refine Finset.sum_eq_zero (fun i _ => ?_)
    rw [if_neg]
    rintro ⟨h0, h1⟩
    rw [snoc_zero'] at h0
    rw [Fin.snoc_last] at h1
    exact hx (h1.trans h0.symm)
  · simp

end Paths

/-! ### The PXP Hamiltonian with a uniform field -/

/-- Number of excited sites. -/
def nx {n : ℕ} (s : Cfg n) : ℕ := (univ.filter (fun j => s.1 j = true)).card

/-- `H_n(μ) = A_n + μ N_n`. -/
noncomputable def Hf (n : ℕ) : Matrix (Cfg n) (Cfg n) R :=
  (adjMat n).map (Int.cast) + μ • Matrix.diagonal (fun s => (nx s : R))

/-- `Mf k n = Tr H_n(μ)^k`. -/
noncomputable def Mf (k n : ℕ) : R := Matrix.trace (Hf μ n ^ k)

/-- Elementary step weight of site `j`: a flip of `j`, or a field event on an excited `j`. -/
def hstep {n : ℕ} (j : Fin n) (a b : Cfg n) : R :=
  (if b.1 = Function.update a.1 j (!a.1 j) then 1 else 0) + (if a = b ∧ a.1 j = true then μ else 0)

lemma sum_ite_eq_singleton {n : ℕ} (S : Finset (Fin n)) :
    (∑ j : Fin n, if S = {j} then (1 : R) else 0) = if S.card = 1 then 1 else 0 := by
  split_ifs with h
  · obtain ⟨j, rfl⟩ := Finset.card_eq_one.1 h
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; rw [if_neg]; intro e; exact hb (Finset.singleton_injective e).symm
    · simp
  · refine Finset.sum_eq_zero (fun j _ => ?_)
    rw [if_neg]; rintro rfl; simp at h

lemma update_iff {n : ℕ} (a b : Fin n → Bool) (j : Fin n) :
    b = Function.update a j (!a j) ↔ univ.filter (fun i => a i ≠ b i) = {j} := by
  constructor
  · rintro rfl
    ext i
    by_cases h : i = j
    · subst h; simp
    · simp [Function.update_of_ne h, h]
  · intro h
    funext i
    by_cases hij : i = j
    · subst hij
      have : i ∈ univ.filter (fun i => a i ≠ b i) := by rw [h]; simp
      simp only [mem_filter, mem_univ, true_and] at this
      rw [Function.update_self]
      cases ha : a i <;> cases hb : b i <;> simp_all
    · have : i ∉ univ.filter (fun i => a i ≠ b i) := by rw [h]; simpa using hij
      simp only [mem_filter, mem_univ, true_and, not_not] at this
      rw [Function.update_of_ne hij]; exact this.symm

lemma Hf_apply {n : ℕ} (a b : Cfg n) : Hf μ n a b = ∑ j, hstep μ j a b := by
  rw [Hf, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.diagonal_apply]
  simp only [hstep, Finset.sum_add_distrib, adjMat, relMat, Matrix.of_apply]
  congr 1
  · simp_rw [update_iff]
    rw [sum_ite_eq_singleton]
    unfold Adj
    split_ifs <;> simp
  · by_cases hab : a = b
    · subst hab
      simp only [true_and, if_true]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, smul_eq_mul, nx]
      ring
    · simp [hab]

/-! ### Closed walks with field events ↔ arrays of marked trajectories -/

/-- Pairwise disjoint label sets. -/
def LPD {n : ℕ} (a : Fin n → MT k) : Prop := ∀ i j, i ≠ j → Disjoint (lab (a i)) (lab (a j))

/-- Union of the label sets. -/
def LU {n : ℕ} (a : Fin n → MT k) : Finset (Fin k) := univ.biUnion (fun i => lab (a i))

/-- Occupations of an array. -/
def occ {n : ℕ} (a : Fin n → MT k) : Fin n → Traj k := fun j => (a j).1

/-- Admissible arrays. -/
def ArrOk {n : ℕ} (a : Fin n → MT k) : Prop :=
  (∀ j, Valid (a j)) ∧ LPD a ∧ LU a = univ ∧ CC (occ a)

instance {n : ℕ} (a : Fin n → MT k) : Decidable (LPD a) := by unfold LPD; infer_instance
instance {n : ℕ} (a : Fin n → MT k) : Decidable (ArrOk a) := by unfold ArrOk; infer_instance

/-- Admissible labelled walks: at each time the labelled site flips, or nothing changes and the
labelled site is excited. -/
def WOk {n : ℕ} (p : (Fin k → Cfg n) × (Fin k → Fin n)) : Prop :=
  ∀ t, (p.1 (finRotate k t)).1 = Function.update (p.1 t).1 (p.2 t) (!(p.1 t).1 (p.2 t)) ∨
    (p.1 t = p.1 (finRotate k t) ∧ (p.1 t).1 (p.2 t) = true)

instance {n : ℕ} (p : (Fin k → Cfg n) × (Fin k → Fin n)) : Decidable (WOk p) := by
  unfold WOk; infer_instance

lemma hstep_eq {n : ℕ} (j : Fin n) (a b : Cfg n) :
    hstep μ j a b = if (b.1 = Function.update a.1 j (!a.1 j) ∨ (a = b ∧ a.1 j = true)) then
      μ ^ (if a = b then 1 else 0) else 0 := by
  unfold hstep
  by_cases h1 : b.1 = Function.update a.1 j (!a.1 j)
  · have hne : a ≠ b := by
      rintro rfl
      have := congrFun h1 j
      rw [Function.update_self] at this
      cases h : a.1 j <;> simp [h] at this
    simp [h1, hne]
  · by_cases h2 : a = b ∧ a.1 j = true
    · simp [h1, h2]
    · simp only [h1, h2, if_false, or_false, zero_add]

/-- The labelled array of a labelled walk. -/
def toArr {n : ℕ} (p : (Fin k → Cfg n) × (Fin k → Fin n)) : Fin n → MT k :=
  fun j => (fun t => (p.1 t).1 j, fun t => decide (p.2 t = j ∧ p.1 t = p.1 (finRotate k t)))

lemma flip_iff_of_WOk {n : ℕ} {p : (Fin k → Cfg n) × (Fin k → Fin n)} (hp : WOk p) (t : Fin k)
    (j : Fin n) :
    ((p.1 (finRotate k t)).1 j ≠ (p.1 t).1 j) ↔ (p.2 t = j ∧ p.1 t ≠ p.1 (finRotate k t)) := by
  rcases hp t with h | ⟨h, -⟩
  · have hne : p.1 t ≠ p.1 (finRotate k t) := by
      intro e
      have := congrFun h (p.2 t)
      rw [Function.update_self, ← e] at this
      cases hh : (p.1 t).1 (p.2 t) <;> simp [hh] at this
    rw [h]
    by_cases hj : j = p.2 t
    · subst hj
      constructor
      · intro _; exact ⟨rfl, hne⟩
      · intro _; rw [Function.update_self]; cases (p.1 t).1 (p.2 t) <;> decide
    · rw [Function.update_of_ne hj]; simp [Ne.symm hj]
  · rw [← h]; simp

lemma lab_toArr {n : ℕ} {p : (Fin k → Cfg n) × (Fin k → Fin n)} (hp : WOk p) (j : Fin n) :
    lab (toArr p j) = univ.filter (fun t => p.2 t = j) := by
  ext t
  simp only [lab, mem_union, mem_flips, marks, mem_filter, mem_univ, true_and, toArr,
    decide_eq_true_eq]
  rw [flip_iff_of_WOk hp]
  constructor
  · rintro (⟨h, -⟩ | ⟨h, -⟩) <;> exact h
  · intro h
    by_cases he : p.1 t = p.1 (finRotate k t)
    · exact Or.inr ⟨h, he⟩
    · exact Or.inl ⟨h, he⟩

lemma arrOk_toArr {n : ℕ} {p : (Fin k → Cfg n) × (Fin k → Fin n)} (hp : WOk p) :
    ArrOk (toArr p) := by
  refine ⟨fun j t ht => ?_, fun i j hij => ?_, ?_, ?_⟩
  · simp only [toArr, decide_eq_true_eq] at ht
    obtain ⟨h1, h2⟩ := ht
    refine ⟨?_, ?_⟩
    · rcases hp t with h | ⟨-, h⟩
      · exfalso
        have := (flip_iff_of_WOk hp t (p.2 t)).1 (by
          rw [h, Function.update_self]; cases (p.1 t).1 (p.2 t) <;> simp)
        exact this.2 h2
      · simp only [toArr]; rw [← h1]; exact h
    · rw [mem_flips]
      simp only [toArr]
      rw [h2]; simp
  · rw [lab_toArr hp, lab_toArr hp, Finset.disjoint_left]
    intro t h1 h2
    simp only [mem_filter, mem_univ, true_and] at h1 h2
    exact hij (h1.symm.trans h2)
  · refine Finset.eq_univ_of_forall (fun t => ?_)
    simp only [LU, mem_biUnion, mem_univ, true_and]
    exact ⟨p.2 t, by rw [lab_toArr hp]; simp⟩
  · exact (legal_iff_CC (occ (toArr p))).1 (fun t => (p.1 t).2)

lemma marks_toArr_card {n : ℕ} (p : (Fin k → Cfg n) × (Fin k → Fin n)) :
    ∑ j, (marks (toArr p j)).card = (univ.filter (fun t => p.1 t = p.1 (finRotate k t))).card := by
  rw [card_eq_sum_card_fiberwise (f := p.2) (t := univ) (fun _ _ => mem_univ _)]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  congr 1
  ext t
  simp [marks, toArr, and_comm]

/-- **Expansion of the weighted trace into arrays.** -/
theorem walks_eq_arrays (n : ℕ) [NeZero k] :
    (∑ c : Fin k → Cfg n, ∏ t, Hf μ n (c t) (c (finRotate k t))) =
      ∑ a : Fin n → MT k, if ArrOk a then ∏ j, wt μ (a j) else 0 := by
  classical
  simp_rw [Hf_apply, Fintype.prod_sum]
  rw [← Fintype.sum_prod_type']
  -- rewrite the product of step weights
  have hprod : ∀ p : (Fin k → Cfg n) × (Fin k → Fin n),
      (∏ t, hstep μ (p.2 t) (p.1 t) (p.1 (finRotate k t))) =
        if WOk p then μ ^ (univ.filter (fun t => p.1 t = p.1 (finRotate k t))).card else 0 := by
    intro p
    simp_rw [hstep_eq]
    rw [Fintype.prod_ite_zero]
    unfold WOk
    split_ifs with h
    · rw [Finset.prod_pow_eq_pow_sum, Finset.card_filter]
    · rfl
  simp_rw [hprod]
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij (fun p _ => toArr p) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp ⊢
    exact arrOk_toArr hp
  · intro p hp p' hp' e
    simp only [mem_filter, mem_univ, true_and] at hp hp'
    have hc : p.1 = p'.1 := by
      funext t; apply Subtype.ext; funext j
      have := congrArg (fun a => (a j).1 t) e
      simpa [toArr] using this
    have hl : p.2 = p'.2 := by
      funext t
      have h1 : t ∈ lab (toArr p (p.2 t)) := by rw [lab_toArr hp]; simp
      rw [e, lab_toArr hp'] at h1
      simp at h1; exact h1.symm
    exact Prod.ext hc hl
  · intro a ha
    simp only [mem_filter, mem_univ, true_and] at ha
    obtain ⟨hv, hpd, hu, hcc⟩ := ha
    have hcov : ∀ t, ∃ j, t ∈ lab (a j) := by
      intro t
      have : t ∈ LU a := by rw [hu]; exact mem_univ t
      simpa [LU] using this
    have hL := (legal_iff_CC (occ a)).2 hcc
    choose ℓ hℓ using hcov
    have huniq : ∀ t j, t ∈ lab (a j) → ℓ t = j := by
      intro t j ht
      by_contra hne
      exact Finset.disjoint_left.1 (hpd _ _ hne) (hℓ t) ht
    let c : Fin k → Cfg n := fun t => ⟨fun j => (a j).1 t, hL t⟩
    -- no flip at `t` outside the labelled site
    have hnoflip : ∀ t j, j ≠ ℓ t → (a j).1 (finRotate k t) = (a j).1 t := by
      intro t j hj
      by_contra hf
      exact hj (huniq t j (mem_union_left _ (mem_flips.2 hf))).symm
    have hcfg : ∀ t, c t = c (finRotate k t) ↔ t ∉ flips (a (ℓ t)).1 := by
      intro t
      constructor
      · intro e hf
        rw [mem_flips] at hf
        apply hf
        have := congrArg (fun s : Cfg n => s.1 (ℓ t)) e
        simp only [c] at this
        exact this.symm
      · intro hnf
        apply Subtype.ext; funext j
        simp only [c]
        by_cases hj : j = ℓ t
        · subst hj
          by_contra hne
          exact hnf (mem_flips.2 (Ne.symm hne))
        · exact (hnoflip t j hj).symm
    refine ⟨(c, ℓ), ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      intro t
      by_cases hf : t ∈ flips (a (ℓ t)).1
      · left
        funext j
        simp only [c]
        by_cases hj : j = ℓ t
        · subst hj
          rw [Function.update_self]
          have := mem_flips.1 hf
          cases h1 : (a (ℓ t)).1 (finRotate k t) <;> cases h2 : (a (ℓ t)).1 t <;> simp_all
        · rw [Function.update_of_ne hj]; exact hnoflip t j hj
      · right
        refine ⟨(hcfg t).2 hf, ?_⟩
        have hm : t ∈ marks (a (ℓ t)) := by
          have := hℓ t
          rw [lab, mem_union] at this
          exact this.resolve_left hf
        simp only [marks, mem_filter, mem_univ, true_and] at hm
        exact (hv _ t hm).1
    · funext j
      refine Prod.ext rfl ?_
      funext t
      simp only [toArr]
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      constructor
      · rintro ⟨rfl, he⟩
        have hnf := (hcfg t).1 he
        have := hℓ t
        rw [lab, mem_union] at this
        have hm := this.resolve_left hnf
        simpa [marks] using hm
      · intro hm
        have hmem : t ∈ marks (a j) := by simp [marks, hm]
        have hlj := huniq t j (mem_union_right _ hmem)
        refine ⟨hlj, (hcfg t).2 ?_⟩
        rw [hlj]; exact (hv j t hm).2
  · intro p hp
    simp only [mem_filter, mem_univ, true_and] at hp
    rw [← marks_toArr_card, ← Finset.prod_pow_eq_pow_sum]
    rfl

/-! ### Site-by-site transfer: weighted arrays ↔ the recursion `g` -/

lemma occ_snoc {n : ℕ} (b : Fin (n + 1) → MT k) (x : MT k) :
    occ (Fin.snoc b x : Fin (n + 2) → MT k) = Fin.snoc (occ b) x.1 := by
  funext j
  induction j using Fin.lastCases with
  | last => simp [occ]
  | cast j => simp [occ]

lemma LPD_snoc {n : ℕ} (b : Fin (n + 1) → MT k) (x : MT k) :
    LPD (Fin.snoc b x : Fin (n + 2) → MT k) ↔ LPD b ∧ Disjoint (LU b) (lab x) := by
  constructor
  · intro h
    refine ⟨fun i j hij => ?_, ?_⟩
    · have := h i.castSucc j.castSucc (fun e => hij (Fin.castSucc_injective _ e))
      simpa only [Fin.snoc_castSucc] using this
    · rw [LU, Finset.disjoint_biUnion_left]
      intro i _
      have := h i.castSucc (Fin.last _) (Fin.castSucc_lt_last i).ne
      simpa only [Fin.snoc_castSucc, Fin.snoc_last] using this
  · rintro ⟨hb, hx⟩ i j hij
    have hx' : ∀ i, Disjoint (lab (b i)) (lab x) := by
      intro i
      rw [LU, Finset.disjoint_biUnion_left] at hx
      exact hx i (mem_univ _)
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact absurd rfl hij
      | cast j => rw [Fin.snoc_last, Fin.snoc_castSucc]; exact (hx' j).symm
    | cast i =>
      induction j using Fin.lastCases with
      | last => rw [Fin.snoc_last, Fin.snoc_castSucc]; exact hx' i
      | cast j =>
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hb i j (fun e => hij (by rw [e]))

lemma LU_snoc {n : ℕ} (b : Fin (n + 1) → MT k) (x : MT k) :
    LU (Fin.snoc b x : Fin (n + 2) → MT k) = LU b ∪ lab x := by
  ext t
  simp only [LU, mem_biUnion, mem_univ, true_and, mem_union]
  constructor
  · rintro ⟨i, hi⟩
    induction i using Fin.lastCases with
    | last => rw [Fin.snoc_last] at hi; exact Or.inr hi
    | cast i => rw [Fin.snoc_castSucc] at hi; exact Or.inl ⟨i, hi⟩
  · rintro (⟨i, hi⟩ | hi)
    · exact ⟨i.castSucc, by rw [Fin.snoc_castSucc]; exact hi⟩
    · exact ⟨Fin.last _, by rw [Fin.snoc_last]; exact hi⟩

lemma valid_snoc {n : ℕ} (b : Fin (n + 1) → MT k) (x : MT k) :
    (∀ j, Valid ((Fin.snoc b x : Fin (n + 2) → MT k) j)) ↔ (∀ j, Valid (b j)) ∧ Valid x := by
  rw [Fin.forall_fin_succ']
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

lemma prod_snoc {n : ℕ} (b : Fin (n + 1) → MT k) (x : MT k) :
    ∏ j, wt μ ((Fin.snoc b x : Fin (n + 2) → MT k) j) = (∏ j, wt μ (b j)) * wt μ x := by
  rw [Fin.prod_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

/-- Weighted number of admissible arrays of length `n+1` with label union `F` ending in `τ`. -/
def wcount (n : ℕ) (τ : MT k) (F : Finset (Fin k)) : R :=
  ∑ a : Fin (n + 1) → MT k,
    if (∀ j, Valid (a j)) ∧ LPD a ∧ LU a = F ∧ CC (occ a) ∧ a (Fin.last n) = τ then
      ∏ j, wt μ (a j) else 0

theorem g_succ_eq_wcount : ∀ (n : ℕ) (τ : MT k) (F : Finset (Fin k)),
    g μ (n + 1) τ F = wcount μ n τ F
  | 0, τ, F => by
    unfold wcount
    rw [Finset.sum_eq_single (fun _ => τ)]
    · simp only [g, δ, true_and, ite_self, Finset.sum_const_zero, add_zero]
      have hPD : LPD (fun _ : Fin 1 => τ) := fun i j hij =>
        absurd (by rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]) hij
      have hCC : CC (occ (fun _ : Fin 1 => τ)) := fun i hi => by omega
      have hU : LU (fun _ : Fin 1 => τ) = lab τ := by simp [LU]
      simp only [hPD, hCC, hU, true_and, and_true, Finset.univ_unique, Finset.prod_singleton]
      by_cases hv : Valid τ
      · by_cases h : lab τ ⊆ F
        · by_cases h' : F \ lab τ = ∅
          · have e : lab τ = F := Finset.Subset.antisymm h (Finset.sdiff_eq_empty_iff_subset.1 h')
            simp [hv, h, h', e]
          · have e : lab τ ≠ F := by rintro rfl; simp at h'
            simp [hv, h, h', e]
        · have e : lab τ ≠ F := by rintro rfl; exact h (Finset.Subset.refl _)
          simp [hv, h, e]
      · simp [hv]
    · intro a _ ha
      rw [if_neg]
      rintro ⟨-, -, -, -, hl⟩
      exact ha (funext fun t => by rw [Fin.fin_one_eq_zero t]; exact hl)
    · simp
  | n + 1, τ', F' => by
    have ih := g_succ_eq_wcount n
    have hR : wcount μ (n + 1) τ' F' = ∑ v : Fin (n + 1) → MT k,
        if ((∀ j, Valid (v j)) ∧ Valid τ') ∧ (LPD v ∧ Disjoint (LU v) (lab τ')) ∧
          LU v ∪ lab τ' = F' ∧ (CC (occ v) ∧ Compat (occ v (Fin.last n)) τ'.1)
        then (∏ j, wt μ (v j)) * wt μ τ' else 0 := by
      unfold wcount
      rw [sum_snoc (α := MT k) (n := n + 1), Finset.sum_eq_single τ']
      · refine Finset.sum_congr rfl (fun v _ => ?_)
        simp only [valid_snoc, LPD_snoc, LU_snoc, occ_snoc, CC_snoc, prod_snoc, Fin.snoc_last,
          and_true]
      · intro x _ hx
        refine Finset.sum_eq_zero (fun v _ => ?_)
        rw [Fin.snoc_last, if_neg]
        rintro ⟨-, -, -, -, h⟩
        exact hx h
      · simp
    rw [hR, g]
    have hδ : δ (n + 1) (F' \ lab τ') = (0 : R) := by simp [δ]
    by_cases hs : Valid τ' ∧ lab τ' ⊆ F'
    · rw [if_pos hs, hδ, zero_add]
      simp_rw [ih]
      unfold wcount
      have e1 : ∀ τ : MT k, (if MC τ τ' then ∑ a : Fin (n + 1) → MT k,
          (if (∀ j, Valid (a j)) ∧ LPD a ∧ LU a = F' \ lab τ' ∧ CC (occ a) ∧
            a (Fin.last n) = τ then ∏ j, wt μ (a j) else 0) else 0) =
          ∑ a : Fin (n + 1) → MT k, (if MC τ τ' ∧ ((∀ j, Valid (a j)) ∧ LPD a ∧
            LU a = F' \ lab τ' ∧ CC (occ a) ∧ a (Fin.last n) = τ) then ∏ j, wt μ (a j) else 0) := by
        intro τ
        split_ifs with hc
        · simp [hc]
        · simp [hc]
      simp_rw [e1]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [Finset.sum_eq_single (v (Fin.last n))]
      · have key : (((∀ j, Valid (v j)) ∧ Valid τ') ∧ (LPD v ∧ Disjoint (LU v) (lab τ')) ∧
            LU v ∪ lab τ' = F' ∧ (CC (occ v) ∧ Compat (occ v (Fin.last n)) τ'.1)) ↔
            (MC (v (Fin.last n)) τ' ∧ ((∀ j, Valid (v j)) ∧ LPD v ∧ LU v = F' \ lab τ' ∧
              CC (occ v) ∧ v (Fin.last n) = v (Fin.last n))) := by
          have := disj_union_iff (LU v) (lab τ') F'
          constructor
          · rintro ⟨⟨h0, -⟩, ⟨h1, h2⟩, h5, ⟨h3, h4⟩⟩
            exact ⟨h4, h0, h1, (this.1 ⟨h2, h5⟩).2, h3, rfl⟩
          · rintro ⟨h4, h0, h1, h5, h3, -⟩
            have := this.2 ⟨hs.2, h5⟩
            exact ⟨⟨h0, hs.1⟩, ⟨h1, this.1⟩, this.2, ⟨h3, h4⟩⟩
        simp only [key]
        split_ifs <;> ring
      · intro τ _ hτ
        rw [if_neg]
        rintro ⟨-, -, -, -, -, h⟩
        exact hτ h.symm
      · simp
    · rw [if_neg hs]
      symm
      refine Finset.sum_eq_zero (fun v _ => ?_)
      rw [if_neg]
      rintro ⟨⟨-, hv⟩, ⟨-, h2⟩, h5, -⟩
      exact hs ⟨hv, ((disj_union_iff _ _ _).1 ⟨h2, h5⟩).1⟩

theorem arrays_eq_sum_g [NeZero k] (n : ℕ) :
    (∑ a : Fin n → MT k, if ArrOk a then ∏ j, wt μ (a j) else 0) = ∑ τ : MT k, g μ n τ univ := by
  cases n with
  | zero =>
    simp only [g, Finset.sum_const_zero]
    refine Finset.sum_eq_zero (fun a _ => ?_)
    rw [if_neg]
    rintro ⟨-, -, h, -⟩
    have : (0 : Fin k) ∈ LU a := by rw [h]; exact mem_univ _
    simp [LU] at this
  | succ n =>
    simp_rw [g_succ_eq_wcount]
    unfold wcount
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_eq_single (a (Fin.last n))]
    · simp only [ArrOk, and_true]
    · intro τ _ hτ
      rw [if_neg]
      rintro ⟨-, -, -, -, h⟩
      exact hτ h.symm
    · simp

/-- `Tr H_n(μ)^k = ∑_τ g n τ univ`. -/
theorem Mf_eq_sum_g (k : ℕ) [NeZero k] (n : ℕ) :
    Mf μ k n = ∑ τ : MT k, g μ n τ univ := by
  unfold Mf
  rw [trace_pow_eq, walks_eq_arrays, arrays_eq_sum_g]

theorem series_Mf_eq_T (k : ℕ) [NeZero k] :
    PowerSeries.mk (fun n => Mf μ k n) = T μ (univ : Finset (Fin k)) := by
  ext n
  rw [coeff_mk, Mf_eq_sum_g, T, map_sum]
  simp [G]

/-- **Main theorem.** For every commutative ring `R`, every `μ ∈ R` and every `k ≥ 1`,
`∑ₙ Tr (Aₙ + μ Nₙ)^k zⁿ · (1 - z - z²)^(k+1)` is a polynomial `P_k ∈ R[z]` of degree
`≤ dz k` (`= 1` for `k = 1`, `= 2k + ⌊k/2⌋ - 2` for `k ≥ 2`). -/
theorem pxp_field_rational (k : ℕ) (hk : 1 ≤ k) :
    ∃ P : Polynomial R, P.natDegree ≤ dz k ∧
      PowerSeries.mk (fun n => Mf μ k n) * (1 - X - X ^ 2) ^ (k + 1) = (P : PowerSeries R) := by
  have : NeZero k := ⟨by omega⟩
  obtain ⟨P, hP, hPT⟩ := good_total μ (k := k) hk
  exact ⟨P, hP, by rw [series_Mf_eq_T]; exact hPT⟩

/-! ### Degree in `μ` (universal coefficient ring `ℤ[μ]`) -/

section MuDegree

open Polynomial in
lemma natDegree_coeff_mul_le {S Q : PowerSeries (Polynomial ℤ)} {a b : ℕ}
    (hS : ∀ n, (PowerSeries.coeff n S).natDegree ≤ a)
    (hQ : ∀ n, (PowerSeries.coeff n Q).natDegree ≤ b) (n : ℕ) :
    (PowerSeries.coeff n (S * Q)).natDegree ≤ a + b := by
  rw [PowerSeries.coeff_mul]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun p _ => ?_)
  exact (Polynomial.natDegree_mul_le).trans (add_le_add (hS _) (hQ _))

lemma natDegree_coeff_D (n : ℕ) :
    (PowerSeries.coeff n (D : PowerSeries (Polynomial ℤ))).natDegree ≤ 0 := by
  unfold D
  rw [map_sub, map_sub]
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ((Polynomial.natDegree_sub_le _ _).trans
    (max_le ?_ ?_)) ?_)
  · rw [PowerSeries.coeff_one]; split_ifs <;> simp
  · rw [PowerSeries.coeff_X]; split_ifs <;> simp
  · rw [PowerSeries.coeff_X_pow]; split_ifs <;> simp

lemma natDegree_coeff_D_pow (e n : ℕ) :
    (PowerSeries.coeff n ((D : PowerSeries (Polynomial ℤ)) ^ e)).natDegree ≤ 0 := by
  induction e generalizing n with
  | zero => rw [pow_zero, PowerSeries.coeff_one]; split_ifs <;> simp
  | succ e ih =>
    rw [pow_succ]
    have := natDegree_coeff_mul_le ih natDegree_coeff_D n
    simpa using this

lemma natDegree_Hf_pow_le {n : ℕ} (e : ℕ) (a b : Cfg n) :
    ((Hf (Polynomial.X : Polynomial ℤ) n ^ e) a b).natDegree ≤ e := by
  induction e generalizing b with
  | zero =>
    rw [pow_zero, Matrix.one_apply]; split_ifs <;> simp
  | succ e ih =>
    rw [pow_succ, Matrix.mul_apply]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun l _ => ?_)
    refine (Polynomial.natDegree_mul_le).trans (add_le_add (ih l) ?_)
    rw [Hf, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.diagonal_apply]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · simp
    · split_ifs
      · rw [smul_eq_mul]
        refine (Polynomial.natDegree_mul_le).trans ?_
        simp
      · simp

/-- **Universal form.** Over `ℤ[μ]` (with `μ = X`), `P_k` has `z`-degree `≤ dz k` and every
`z`-coefficient has `μ`-degree `≤ k`. -/
theorem pxp_field_rational_universal (k : ℕ) (hk : 1 ≤ k) :
    ∃ P : Polynomial (Polynomial ℤ), P.natDegree ≤ dz k ∧
      (∀ i, (P.coeff i).natDegree ≤ k) ∧
      PowerSeries.mk (fun n => Mf (Polynomial.X : Polynomial ℤ) k n) * (1 - X - X ^ 2) ^ (k + 1) =
        (P : PowerSeries (Polynomial ℤ)) := by
  obtain ⟨P, hP, hPe⟩ := pxp_field_rational (Polynomial.X : Polynomial ℤ) k hk
  refine ⟨P, hP, fun i => ?_, hPe⟩
  have hS : ∀ n, (PowerSeries.coeff n (PowerSeries.mk (fun n =>
      Mf (Polynomial.X : Polynomial ℤ) k n))).natDegree ≤ k := by
    intro n
    rw [PowerSeries.coeff_mk, Mf, Matrix.trace]
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ (fun a _ => natDegree_Hf_pow_le k a a)
  have := natDegree_coeff_mul_le hS (natDegree_coeff_D_pow (k + 1)) i
  have hD : (D : PowerSeries (Polynomial ℤ)) = 1 - X - X ^ 2 := rfl
  rw [hD, hPe, Polynomial.coeff_coe] at this
  simpa using this

end MuDegree

end APEX.PXP.Field

