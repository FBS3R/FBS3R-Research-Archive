import APEX.Transfer.UniversalKCMCore
import APEX.Transfer.UniversalParity
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Kinetically constrained automata: universal rationality of spectral moments

**Setting.**  `Q` finite, `R` any legality relation for neighbouring pairs (take `R = ⊤` for the
usual kinetically constrained models, where all configurations are allowed), `H` any move
relation and `C : Option Q → Q → Q → Option Q → Prop` any kinetic rule: a site `j` with left
neighbour `l` and right neighbour `r` (`none` at a free boundary) may move `a ↦ b` iff
`H a b`, `C l a b r`, and the new configuration is legal.

* `kChainMat R H C n` : open chain, `n` sites, free boundaries (`l = none` for site `0`,
  `r = none` for site `n - 1`).  (A fixed boundary state `q` is the special case of the rule
  `C' l a b r = C (l.orElse q) a b (r.orElse q)`.)
* `kRingMat R H C n` : ring, neighbours `j ∓ 1 mod n`.

These cover PXP-as-KCM (`C l a b r ↔ l ≠ some 1 ∧ r ≠ some 1`), Fredrickson–Andersen
(`C l a b r ↔ l = some 1 ∨ r = some 1`), East (`C l a b r ↔ l = some 1`), and the
legality-only automata of `Universal.lean` (`C = ⊤`).

**Theorems.**  For every `k ≥ 1` there are `P, P' ∈ ℤ[z]` with
* `kchain_rational` : `(∑ₙ Tr (kChainMat R H C n)^k zⁿ) · det(1 - z T0)^(⌊k/2⌋+1) = P`,
* `kring_rational`  : `(∑ₙ Tr (kRingMat R H C n)^k zⁿ) · det(1 - z T0)^(⌊k/2⌋+1) = P'`,
with `T0 = T0 R` the 0/1 matrix of `R` (constant trajectories); for `R = ⊤`, `T0` is the all-ones
matrix and `det(1 - z T0) = 1 - |Q| z` (`charpolyRev_T0_top`).  The kinetic rule does not change
the denominator.  Odd moments vanish for bipartite `H` (`kchain_odd_moment_eq_zero`,
`kring_odd_moment_eq_zero`).
-/

namespace APEX.Transfer.Universal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset PowerSeries

variable {Q : Type*} [Fintype Q] [DecidableEq Q]
variable (R H : Q → Q → Prop) [DecidableRel R] [DecidableRel H]
variable (C : Option Q → Q → Q → Option Q → Prop) [∀ l a b r, Decidable (C l a b r)]
variable {k : ℕ}

/-! ### Configurations, neighbours, kinetic adjacency -/

/-- Left neighbour value of site `j` (`bl` for site `0`). -/
def leftC {n : ℕ} (bl : Option Q) (x : Fin n → Q) (j : Fin n) : Option Q :=
  if h : j.val = 0 then bl else some (x ⟨j.val - 1, by omega⟩)

/-- Right neighbour value of site `j` (`br` for the last site). -/
def rightC {n : ℕ} (br : Option Q) (x : Fin n → Q) (j : Fin n) : Option Q :=
  if h : j.val + 1 < n then some (x ⟨j.val + 1, h⟩) else br

section KAdj

variable {n : ℕ} (Leg : (Fin n → Q) → Prop) [DecidablePred Leg] (bl br : (Fin n → Q) → Option Q)

/-- Kinetic single-site-move adjacency. -/
def KAdj (x y : Cfg Leg) : Prop :=
  (univ.filter (fun j => x.1 j ≠ y.1 j)).card = 1 ∧
    ∀ j, x.1 j ≠ y.1 j → H (x.1 j) (y.1 j) ∧
      C (leftC (bl x.1) x.1 j) (x.1 j) (y.1 j) (rightC (br x.1) x.1 j)

instance : DecidableRel (KAdj H C Leg bl br) := fun _ _ => by unfold KAdj; infer_instance

/-- Adjacency matrix of the kinetically constrained configuration graph. -/
def kMat : Matrix (Cfg Leg) (Cfg Leg) ℤ := APEX.PXP.relMat (KAdj H C Leg bl br)

/-- Kinetic condition on an array, read time slice by time slice. -/
def KCond (a : Fin n → Traj Q k) : Prop :=
  ∀ t j, a j t ≠ a j (finRotate k t) → H (a j t) (a j (finRotate k t)) ∧
    C (leftC (bl (fun i => a i t)) (fun i => a i t) j) (a j t) (a j (finRotate k t))
      (rightC (br (fun i => a i t)) (fun i => a i t) j)

instance (a : Fin n → Traj Q k) : Decidable (KCond H C bl br a) := by
  unfold KCond; infer_instance

theorem kcard_walks_eq_card_arrays :
    (∑ c : Fin k → Cfg Leg,
        if ∀ t, KAdj H C Leg bl br (c t) (c (finRotate k t)) then (1 : ℤ) else 0) =
      ∑ a : Fin n → Traj Q k,
        if PD a ∧ U a = univ ∧ (∀ t, Leg (fun j => a j t)) ∧ KCond H C bl br a then 1 else 0 := by
  classical
  rw [← sum_filter, ← sum_filter]
  simp only [sum_const, nsmul_eq_mul, mul_one]
  congr 1
  refine card_bij (fun c _ => fun j t => (c t).1 j) ?_ ?_ ?_
  · intro c hc
    simp only [mem_filter, mem_univ, true_and] at hc ⊢
    have h1 := (one_flip_iff (k := k) (fun j t => (c t).1 j)).1 (fun t => (hc t).1)
    exact ⟨h1.1, h1.2, fun t => (c t).2, fun t j hj => (hc t).2 j hj⟩
  · intro c _ c' _ h
    funext t
    apply Subtype.ext
    funext j
    exact congrFun (congrFun h j) t
  · intro a ha
    simp only [mem_filter, mem_univ, true_and] at ha
    refine ⟨fun t => ⟨fun j => a j t, ha.2.2.1 t⟩, ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and]
    intro t
    exact ⟨(one_flip_iff a).2 ⟨ha.1, ha.2.1⟩ t, fun j hj => ha.2.2.2 t j hj⟩

theorem trace_kMat_pow [NeZero k] :
    Matrix.trace (kMat H C Leg bl br ^ k) = ∑ a : Fin n → Traj Q k,
        if PD a ∧ U a = univ ∧ (∀ t, Leg (fun j => a j t)) ∧ KCond H C bl br a then 1 else 0 := by
  rw [kMat, APEX.PXP.trace_relMat_pow, kcard_walks_eq_card_arrays]

end KAdj

/-- Open chain with free boundaries. -/
def kChainMat (n : ℕ) :=
  kMat H C (LegChain R (n := n)) (fun _ => none) (fun _ => none)

/-- Ring boundary data: the left neighbour of site `0` is site `n-1`. -/
def ringL {n : ℕ} (x : Fin n → Q) : Option Q := if h : 0 < n then some (x ⟨n - 1, by omega⟩) else none

/-- Ring boundary data: the right neighbour of site `n-1` is site `0`. -/
def ringR {n : ℕ} (x : Fin n → Q) : Option Q := if h : 0 < n then some (x ⟨0, h⟩) else none

/-- Ring. -/
def kRingMat (n : ℕ) := kMat H C (LegRing R (n := n)) ringL ringR

/-! ### Trajectory-level neighbours -/

/-- Left neighbour trajectory of site `j` (`l₀` for site `0`). -/
def nbL (l₀ : OTraj Q k) {m : ℕ} (a : Fin m → Traj Q k) (j : Fin m) : OTraj Q k :=
  if h : j.val = 0 then l₀ else lift (a ⟨j.val - 1, by omega⟩)

/-- Right neighbour trajectory of site `j` (`ρ` for the last site). -/
def nbR (ρ : OTraj Q k) {m : ℕ} (a : Fin m → Traj Q k) (j : Fin m) : OTraj Q k :=
  if h : j.val + 1 < m then lift (a ⟨j.val + 1, h⟩) else ρ

lemma kcond_iff {n : ℕ} (bl br : (Fin n → Q) → Option Q) (a : Fin n → Traj Q k)
    (l₀ ρ : OTraj Q k)
    (hl : ∀ t j, leftC (bl (fun i => a i t)) (fun i => a i t) j = nbL l₀ a j t)
    (hr : ∀ t j, rightC (br (fun i => a i t)) (fun i => a i t) j = nbR ρ a j t) :
    KCond H C bl br a ↔ ∀ j, KOk H C (nbL l₀ a j) (a j) (nbR ρ a j) := by
  unfold KCond KOk
  constructor
  · intro h j t ht
    have := h t j (Ne.symm ht)
    rwa [hl, hr] at this
  · intro h t j ht
    have := h j t (Ne.symm ht)
    rwa [hl, hr]

/-- All kinetic conditions except that of the last site. -/
def KOKs (l₀ : OTraj Q k) {n : ℕ} (a : Fin (n + 1) → Traj Q k) : Prop :=
  ∀ i : Fin n, KOk H C (nbL l₀ a i.castSucc) (a i.castSucc) (lift (a i.succ))

instance (l₀ : OTraj Q k) {n : ℕ} (a : Fin (n + 1) → Traj Q k) : Decidable (KOKs H C l₀ a) := by
  unfold KOKs; infer_instance

lemma nbL_snoc_castSucc (l₀ : OTraj Q k) {n : ℕ} (v : Fin (n + 1) → Traj Q k) (x : Traj Q k)
    (i : Fin (n + 1)) :
    nbL l₀ (Fin.snoc v x : Fin (n + 2) → Traj Q k) i.castSucc = nbL l₀ v i := by
  unfold nbL
  by_cases h : i.val = 0
  · simp [h]
  · simp only [Fin.coe_castSucc, h, dite_false]
    rw [show (⟨i.val - 1, by omega⟩ : Fin (n + 2)) = Fin.castSucc ⟨i.val - 1, by omega⟩ from
      Fin.ext (by simp), Fin.snoc_castSucc]

lemma nbL_snoc_last (l₀ : OTraj Q k) {n : ℕ} (v : Fin (n + 1) → Traj Q k) (x : Traj Q k) :
    nbL l₀ (Fin.snoc v x : Fin (n + 2) → Traj Q k) (Fin.last (n + 1)) = lift (v (Fin.last n)) := by
  unfold nbL
  simp only [Fin.val_last, Nat.add_eq_zero_iff, one_ne_zero, and_false, dite_false]
  rw [show (⟨n + 1 - 1, by omega⟩ : Fin (n + 2)) = Fin.castSucc (Fin.last n) from
    Fin.ext (by simp), Fin.snoc_castSucc]

lemma KOKs_snoc (l₀ : OTraj Q k) {n : ℕ} (v : Fin (n + 1) → Traj Q k) (x : Traj Q k) :
    KOKs H C l₀ (Fin.snoc v x : Fin (n + 2) → Traj Q k) ↔
      KOKs H C l₀ v ∧ KOk H C (nbL l₀ v (Fin.last n)) (v (Fin.last n)) (lift x) := by
  unfold KOKs
  rw [Fin.forall_fin_succ']
  apply and_congr
  · apply forall_congr'
    intro i
    rw [nbL_snoc_castSucc, Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
  · rw [nbL_snoc_castSucc, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]

lemma allKOk_iff (l₀ ρ : OTraj Q k) {m : ℕ} (a : Fin (m + 1) → Traj Q k) :
    (∀ j, KOk H C (nbL l₀ a j) (a j) (nbR ρ a j)) ↔
      KOKs H C l₀ a ∧ KOk H C (nbL l₀ a (Fin.last m)) (a (Fin.last m)) ρ := by
  unfold KOKs
  rw [Fin.forall_fin_succ']
  apply and_congr
  · apply forall_congr'
    intro i
    have : nbR ρ a i.castSucc = lift (a i.succ) := by
      unfold nbR
      rw [dif_pos (by simp)]
      congr 2
    rw [this]
  · have : nbR ρ a (Fin.last m) = ρ := by
      unfold nbR; rw [dif_neg (by simp)]
    rw [this]

/-! ### The kinetic transfer recursion counts arrays -/

/-- Weighted count of open arrays of length `n+1` (virtual left neighbour `p.1` of site `0`,
array `p.2`): flip sets disjoint with union `F`, `CC`, all kinetic conditions but the last
site's, last trajectory `β`, left neighbour of the last site `μ`. -/
def kcnt (w : OTraj Q k → Traj Q k → ℤ) (n : ℕ) (μ : OTraj Q k) (β : Traj Q k)
    (F : Finset (Fin k)) : ℤ :=
  ∑ p : OTraj Q k × (Fin (n + 1) → Traj Q k),
    if (PD p.2 ∧ CC R p.2 ∧ U p.2 = F ∧ KOKs H C p.1 p.2) ∧
      p.2 (Fin.last n) = β ∧ nbL p.1 p.2 (Fin.last n) = μ then w p.1 (p.2 0) else 0

/-- Collapsing two outer sums against an inner indicator. -/
lemma collapse {A B P : Type*} [Fintype A] [Fintype B] [Fintype P] [DecidableEq A]
    [DecidableEq B] (S : A → B → Prop) [∀ a b, Decidable (S a b)] (T : P → Prop)
    [DecidablePred T] (fa : P → A) (fb : P → B) (h : P → ℤ) :
    (∑ a, ∑ b, if S a b then ∑ p, (if T p ∧ fa p = a ∧ fb p = b then h p else 0) else 0) =
      ∑ p, if T p ∧ S (fa p) (fb p) then h p else 0 := by
  have e1 : ∀ a b, (if S a b then ∑ p, (if T p ∧ fa p = a ∧ fb p = b then h p else 0) else 0) =
      ∑ p, (if S a b ∧ T p ∧ fa p = a ∧ fb p = b then h p else 0) := by
    intro a b
    split_ifs with hs
    · simp [hs]
    · simp [hs]
  simp_rw [e1]
  conv_lhs => arg 2; ext a; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl (fun p _ => ?_)
  rw [sum_eq_single (fa p)]
  · rw [sum_eq_single (fb p)]
    · refine if_congr ?_ rfl rfl
      tauto
    · intro b _ hb
      rw [if_neg]
      rintro ⟨-, -, -, h⟩; exact hb h.symm
    · simp
  · intro a _ ha
    refine sum_eq_zero (fun b _ => if_neg ?_)
    rintro ⟨-, -, h, -⟩; exact ha h.symm
  · simp

theorem kg_succ_eq_kcnt (w : OTraj Q k → Traj Q k → ℤ) :
    ∀ (n : ℕ) (μ : OTraj Q k) (β : Traj Q k) (F : Finset (Fin k)),
      kg R H C w (n + 1) μ β F = kcnt R H C w n μ β F
  | 0, μ, β, F => by
    unfold kcnt
    rw [Fintype.sum_prod_type, sum_eq_single μ]
    · rw [sum_eq_single (fun _ => β)]
      · simp only [kg, true_and, ite_self, sum_const_zero, add_zero]
        have hPD : PD (fun _ : Fin 1 => β) := fun i j hij => absurd (Subsingleton.elim i j) hij
        have hCC : CC R (fun _ : Fin 1 => β) := fun i hi => by omega
        have hU : U (fun _ : Fin 1 => β) = flips β := by simp [U]
        have hK : KOKs H C μ (fun _ : Fin 1 => β) := fun i => i.elim0
        have hn : nbL μ (fun _ : Fin 1 => β) (Fin.last 0) = μ := by simp [nbL]
        simp only [hPD, hCC, hU, hK, hn, true_and, and_true]
        by_cases h : flips β ⊆ F
        · rw [if_pos h]
          by_cases h' : F \ flips β = ∅
          · have hF : flips β = F := Subset.antisymm h (sdiff_eq_empty_iff_subset.1 h')
            rw [if_pos h', if_pos hF]
          · rw [if_neg h', if_neg]
            rintro rfl; simp at h'
        · rw [if_neg h, if_neg]
          rintro rfl; exact h (Subset.refl _)
      · intro a _ ha
        rw [if_neg]
        rintro ⟨-, hl, -⟩
        exact ha (funext fun t => by rw [Fin.fin_one_eq_zero t]; exact hl)
      · simp
    · intro l _ hl
      refine sum_eq_zero (fun a _ => if_neg ?_)
      rintro ⟨-, -, hn⟩
      apply hl
      simpa [nbL] using hn
    · simp
  | n + 1, μ', x, F' => by
    have ih := kg_succ_eq_kcnt w n
    rw [kg]
    simp only [show n + 1 ≠ 0 from by omega, false_and, if_false, zero_add]
    -- right-hand side as a sum over (virtual left neighbour, shorter array)
    have hR : kcnt R H C w (n + 1) μ' x F' = ∑ p : OTraj Q k × (Fin (n + 1) → Traj Q k),
        if ((PD p.2 ∧ CC R p.2 ∧ U p.2 = F' \ flips x ∧ KOKs H C p.1 p.2) ∧ flips x ⊆ F') ∧
          (μ' = lift (p.2 (Fin.last n)) ∧ Compat R (p.2 (Fin.last n)) x ∧
            KOk H C (nbL p.1 p.2 (Fin.last n)) (p.2 (Fin.last n)) (lift x))
        then w p.1 (p.2 0) else 0 := by
      unfold kcnt
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine sum_congr rfl (fun l _ => ?_)
      rw [APEX.PXP.sum_snoc (α := Traj Q k) (n := n + 1), sum_eq_single x]
      · refine sum_congr rfl (fun v _ => ?_)
        dsimp only
        rw [snoc_zero]
        refine if_congr ?_ rfl rfl
        simp only [PD_snoc, CC_snoc, U_snoc, KOKs_snoc, Fin.snoc_last, nbL_snoc_last, true_and]
        have := disj_union_iff (U v) (flips x) F'
        constructor
        · rintro ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, ⟨h6, h7⟩⟩, h8⟩
          have := this.1 ⟨h2, h5⟩
          exact ⟨⟨⟨h1, h3, this.2, h6⟩, this.1⟩, h8.symm, h4, h7⟩
        · rintro ⟨⟨⟨h1, h3, h5, h6⟩, hs⟩, h8, h4, h7⟩
          have := this.2 ⟨hs, h5⟩
          exact ⟨⟨⟨h1, this.1⟩, ⟨h3, h4⟩, this.2, ⟨h6, h7⟩⟩, h8.symm⟩
      · intro y _ hy
        refine sum_eq_zero (fun v _ => ?_)
        dsimp only
        rw [if_neg]
        rintro ⟨⟨-, -, -, -⟩, h, -⟩
        rw [Fin.snoc_last] at h
        exact hy h
      · simp
    rw [hR]
    by_cases hs : flips x ⊆ F'
    · rw [if_pos hs]
      simp_rw [ih]
      unfold kcnt
      have e : ∀ β : Traj Q k, (if μ' = lift β ∧ Compat R β x then
          ∑ ν : OTraj Q k, (if KOk H C ν β (lift x) then
            ∑ p : OTraj Q k × (Fin (n + 1) → Traj Q k),
              (if (PD p.2 ∧ CC R p.2 ∧ U p.2 = F' \ flips x ∧ KOKs H C p.1 p.2) ∧
                p.2 (Fin.last n) = β ∧ nbL p.1 p.2 (Fin.last n) = ν then w p.1 (p.2 0) else 0)
            else 0) else 0) =
          ∑ ν : OTraj Q k, (if (μ' = lift β ∧ Compat R β x ∧ KOk H C ν β (lift x)) then
            ∑ p : OTraj Q k × (Fin (n + 1) → Traj Q k),
              (if (PD p.2 ∧ CC R p.2 ∧ U p.2 = F' \ flips x ∧ KOKs H C p.1 p.2) ∧
                p.2 (Fin.last n) = β ∧ nbL p.1 p.2 (Fin.last n) = ν then w p.1 (p.2 0) else 0)
            else 0) := by
        intro β
        split_ifs with h1
        · refine sum_congr rfl (fun ν _ => ?_)
          by_cases h2 : KOk H C ν β (lift x) <;> simp [h1, h2]
        · refine (sum_eq_zero (fun ν _ => ?_)).symm
          rw [if_neg]; tauto
      simp_rw [e]
      rw [collapse (fun β ν => μ' = lift β ∧ Compat R β x ∧ KOk H C ν β (lift x))
        (fun p : OTraj Q k × (Fin (n + 1) → Traj Q k) =>
          PD p.2 ∧ CC R p.2 ∧ U p.2 = F' \ flips x ∧ KOKs H C p.1 p.2)
        (fun p => p.2 (Fin.last n)) (fun p => nbL p.1 p.2 (Fin.last n)) (fun p => w p.1 (p.2 0))]
      refine sum_congr rfl (fun p _ => if_congr ?_ rfl rfl)
      tauto
    · rw [if_neg hs]
      symm
      refine sum_eq_zero (fun p _ => if_neg ?_)
      rintro ⟨⟨-, h⟩, -⟩
      exact hs h

/-- Closing the chain/ring: totals of the recursion. -/
theorem kg_total (w : OTraj Q k → Traj Q k → ℤ) (m : ℕ) (S : Traj Q k → OTraj Q k → Prop)
    [∀ β μ, Decidable (S β μ)] :
    (∑ β : Traj Q k, ∑ μ : OTraj Q k,
        if S β μ then kg R H C w (m + 1) μ β univ else 0) =
      ∑ p : OTraj Q k × (Fin (m + 1) → Traj Q k),
        if (PD p.2 ∧ CC R p.2 ∧ U p.2 = univ ∧ KOKs H C p.1 p.2) ∧
          S (p.2 (Fin.last m)) (nbL p.1 p.2 (Fin.last m)) then w p.1 (p.2 0) else 0 := by
  simp_rw [kg_succ_eq_kcnt]
  unfold kcnt
  exact collapse S _ _ _ _

/-! ### Main theorems -/

lemma kchain_cond_iff {n : ℕ} (a : Fin (n + 1) → Traj Q k) :
    KCond H C (fun _ => none) (fun _ => none) a ↔
      KOKs H C bnd a ∧ KOk H C (nbL bnd a (Fin.last n)) (a (Fin.last n)) bnd := by
  rw [kcond_iff H C _ _ a bnd bnd, allKOk_iff]
  · intro t j
    unfold leftC nbL
    split_ifs <;> rfl
  · intro t j
    unfold rightC nbR
    split_ifs <;> rfl

/-- Initial weight of the open chain: free left boundary. -/
def wchain : OTraj Q k → Traj Q k → ℤ := fun l _ => if l = bnd then 1 else 0

theorem kchain_trace [NeZero k] (n : ℕ) :
    Matrix.trace (kChainMat R H C n ^ k) = ∑ β : Traj Q k, ∑ μ : OTraj Q k,
      (if KOk H C μ β bnd then kg R H C wchain n μ β univ else 0) := by
  rw [kChainMat, trace_kMat_pow]
  cases n with
  | zero =>
    simp only [kg, ite_self, sum_const_zero]
    exact sum_arrays_zero (fun a => (∀ t, LegChain R (fun j => a j t)) ∧
      KCond H C (fun _ => none) (fun _ => none) a)
  | succ m =>
    rw [kg_total, Fintype.sum_prod_type, sum_eq_single bnd]
    · refine sum_congr rfl (fun a _ => ?_)
      unfold wchain
      dsimp only
      simp only [legChain_iff, kchain_cond_iff, if_true]
      refine if_congr ?_ rfl rfl
      tauto
    · intro l _ hl
      refine sum_eq_zero (fun a _ => ?_)
      simp [wchain, hl]
    · simp

lemma kring_cond_iff {m : ℕ} (a : Fin (m + 1) → Traj Q k) :
    KCond H C ringL ringR a ↔
      KOKs H C (lift (a (Fin.last m))) a ∧
        KOk H C (nbL (lift (a (Fin.last m))) a (Fin.last m)) (a (Fin.last m)) (lift (a 0)) := by
  rw [kcond_iff H C _ _ a (lift (a (Fin.last m))) (lift (a 0)), allKOk_iff]
  · intro t j
    unfold leftC nbL ringL
    split_ifs <;> first | rfl | (exfalso; omega) | (simp only [lift]; congr 2; ext; simp)
  · intro t j
    unfold rightC nbR ringR
    split_ifs <;> first | rfl | (exfalso; omega) | (simp only [lift])

/-- Initial weight of the ring: site `0` is `s` and its (virtual) left neighbour is `τ`. -/
def wring (s τ : Traj Q k) : OTraj Q k → Traj Q k → ℤ :=
  fun l b => if l = lift τ ∧ b = s then 1 else 0

lemma lift_injective : Function.Injective (lift : Traj Q k → OTraj Q k) := by
  intro β γ h
  funext t
  have := congrFun h t
  simpa [lift] using this

theorem kring_trace [NeZero k] (n : ℕ) :
    Matrix.trace (kRingMat R H C n ^ k) = ∑ s : Traj Q k, ∑ τ : Traj Q k, ∑ β : Traj Q k,
      ∑ μ : OTraj Q k, (if β = τ ∧ KOk H C μ β (lift s) ∧ Compat R β s then
        kg R H C (wring s τ) n μ β univ else 0) := by
  rw [kRingMat, trace_kMat_pow]
  cases n with
  | zero =>
    simp only [kg, ite_self, sum_const_zero]
    exact sum_arrays_zero (fun a => (∀ t, LegRing R (fun j => a j t)) ∧
      KCond H C ringL ringR a)
  | succ m =>
    simp_rw [kg_total]
    symm
    -- move the sum over the array outside
    conv_lhs => arg 2; ext s; rw [sum_comm]
    rw [sum_comm]
    rw [Fintype.sum_prod_type]
    rw [sum_comm]
    refine sum_congr rfl (fun a _ => ?_)
    dsimp only
    rw [sum_eq_single (lift (a (Fin.last m)))]
    · rw [sum_eq_single (a 0)]
      · rw [sum_eq_single (a (Fin.last m))]
        · unfold wring
          simp only [and_self, if_true, legRing_iff, kring_cond_iff]
          refine if_congr ?_ rfl rfl
          tauto
        · intro τ _ hτ
          rw [if_neg]
          rintro ⟨-, h, -⟩
          exact hτ h.symm
        · simp
      · intro s _ hs
        refine sum_eq_zero (fun τ _ => ?_)
        unfold wring
        simp [Ne.symm hs]
      · simp
    · intro l _ hl
      refine sum_eq_zero (fun s _ => sum_eq_zero (fun τ _ => ?_))
      by_cases h : (PD a ∧ CC R a ∧ U a = univ ∧ KOKs H C l a) ∧ a (Fin.last m) = τ ∧
          KOk H C (nbL l a (Fin.last m)) (a (Fin.last m)) (lift s) ∧ Compat R (a (Fin.last m)) s
      · rw [if_pos h]
        unfold wring
        rw [if_neg]
        rintro ⟨hl', -⟩
        exact hl (hl'.trans (by rw [h.2.1]))
      · rw [if_neg h]
    · simp

theorem kchain_series [NeZero k] :
    PowerSeries.mk (fun n => Matrix.trace (kChainMat R H C n ^ k)) =
      ∑ β : Traj Q k, ∑ μ : OTraj Q k,
        (if KOk H C μ β bnd then KG R H C wchain μ β univ else 0) := by
  ext n
  rw [coeff_mk, kchain_trace, map_sum]
  refine sum_congr rfl (fun β _ => ?_)
  rw [map_sum]
  refine sum_congr rfl (fun μ _ => ?_)
  split_ifs <;> simp [KG]

theorem kring_series [NeZero k] :
    PowerSeries.mk (fun n => Matrix.trace (kRingMat R H C n ^ k)) =
      ∑ s : Traj Q k, ∑ τ : Traj Q k, ∑ β : Traj Q k, ∑ μ : OTraj Q k,
        (if β = τ ∧ KOk H C μ β (lift s) ∧ Compat R β s then
          KG R H C (wring s τ) μ β univ else 0) := by
  ext n
  rw [coeff_mk, kring_trace]
  simp only [map_sum]
  refine sum_congr rfl (fun s _ => sum_congr rfl (fun τ _ => sum_congr rfl
    (fun β _ => sum_congr rfl (fun μ _ => ?_))))
  split_ifs <;> simp [KG]

/-- **Kinetically constrained automata, open chain.**  For every `k ≥ 1`:
`(∑ₙ Tr (kChainMat R H C n)^k zⁿ) · det(1 - z T0)^(⌊k/2⌋+1) ∈ ℤ[z]`. -/
theorem kchain_rational (hk : 1 ≤ k) :
    ∃ P : Polynomial ℤ,
      PowerSeries.mk (fun n => Matrix.trace (kChainMat R H C n ^ k)) *
        (((T0 R).charpolyRev : Polynomial ℤ) : PowerSeries ℤ) ^ (k / 2 + 1) =
          (P : PowerSeries ℤ) := by
  have : NeZero k := ⟨by omega⟩
  rw [kchain_series]
  exact Good.sum _ _ (fun β _ => Good.sum _ _ (fun μ _ =>
    Good.ite _ (fun _ => kgood_all R H C _ μ β)))

/-- **Kinetically constrained automata, ring.**  For every `k ≥ 1`:
`(∑ₙ Tr (kRingMat R H C n)^k zⁿ) · det(1 - z T0)^(⌊k/2⌋+1) ∈ ℤ[z]`. -/
theorem kring_rational (hk : 1 ≤ k) :
    ∃ P : Polynomial ℤ,
      PowerSeries.mk (fun n => Matrix.trace (kRingMat R H C n ^ k)) *
        (((T0 R).charpolyRev : Polynomial ℤ) : PowerSeries ℤ) ^ (k / 2 + 1) =
          (P : PowerSeries ℤ) := by
  have : NeZero k := ⟨by omega⟩
  rw [kring_series]
  exact Good.sum _ _ (fun s _ => Good.sum _ _ (fun τ _ => Good.sum _ _ (fun β _ =>
    Good.sum _ _ (fun μ _ => Good.ite _ (fun _ => kgood_all R H C _ μ β)))))

/-- For `R = ⊤` (all configurations allowed) the denominator is `1 - |Q| z`. -/
theorem charpolyRev_T0_top :
    (T0 (fun _ _ : Q => True)).charpolyRev = 1 - Polynomial.C (Fintype.card Q : ℤ) * Polynomial.X := by
  rw [Matrix.charpolyRev, show (1 - (Polynomial.X : Polynomial ℤ) •
      (T0 (fun _ _ : Q => True)).map Polynomial.C) =
      1 + Matrix.replicateCol Unit (fun _ : Q => -(Polynomial.X : Polynomial ℤ)) *
        Matrix.replicateRow Unit (fun _ : Q => (1 : Polynomial ℤ)) by
    ext i j
    simp [T0, Matrix.replicateCol, Matrix.replicateRow, Matrix.mul_apply, Matrix.one_apply,
      sub_eq_add_neg],
    Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct, sub_eq_add_neg]

/-- Odd moments vanish for bipartite `H` (kinetic chain). -/
theorem kchain_odd_moment_eq_zero (c : Q → Bool) (hc : ∀ a b, H a b → c a ≠ c b)
    (hk : Odd k) (n : ℕ) : Matrix.trace (kChainMat R H C n ^ k) = 0 :=
  trace_relMat_pow_odd _ (fun x => parity c x.1)
    (fun x y h => parity_step H c hc x.1 y.1 h.1 (fun j hj => (h.2 j hj).1)) hk

/-- Odd moments vanish for bipartite `H` (kinetic ring). -/
theorem kring_odd_moment_eq_zero (c : Q → Bool) (hc : ∀ a b, H a b → c a ≠ c b)
    (hk : Odd k) (n : ℕ) : Matrix.trace (kRingMat R H C n ^ k) = 0 :=
  trace_relMat_pow_odd _ (fun x => parity c x.1)
    (fun x y h => parity_step H c hc x.1 y.1 h.1 (fun j hj => (h.2 j hj).1)) hk

/-- Sanity check (Fredrickson–Andersen, open chain, `n = 3`): `Tr A² = 14`. -/
theorem fa_chain_example :
    Matrix.trace (kChainMat (fun _ _ : Bool => True) (fun a b : Bool => a ≠ b)
      (fun l _ _ r => l = some true ∨ r = some true) 3 ^ 2) = 14 := by
  decide +kernel

/-- Sanity check (East model, ring, `n = 4`): `Tr A² = 32`. -/
theorem east_ring_example :
    Matrix.trace (kRingMat (fun _ _ : Bool => True) (fun a b : Bool => a ≠ b)
      (fun l _ _ _ => l = some true) 4 ^ 2) = 32 := by
  decide +kernel

end APEX.Transfer.Universal

