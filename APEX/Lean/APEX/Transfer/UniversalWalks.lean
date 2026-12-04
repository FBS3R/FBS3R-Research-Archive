import APEX.Transfer.UniversalCore
import APEX.PXP.Walks

/-!
# Universal constraint automata: closed walks = trajectory arrays = transfer counts

* `Cfg Leg`, `Adj H` : for any legality predicate `Leg` on words `Fin n → Q`, the legal
  configurations, and single-site-move adjacency: two configurations are adjacent iff they
  differ at exactly one site `j`, and there the change `x j ↦ y j` is an allowed move `H`.
* `card_walks_eq_card_arrays` : cyclic closed walks of length `k` in the configuration graph ↔
  arrays of site trajectories with pairwise disjoint flip sets covering all times, all `Ok`,
  legal at every time.
* `g_succ_eq_count` : the transfer recursion `g w` of `UniversalCore` counts arrays (open chain,
  neighbours `Compat`), weighted by `w` of the first trajectory.
-/

namespace APEX.Transfer.Universal

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

variable {Q : Type*} [Fintype Q] [DecidableEq Q]
variable (R H : Q → Q → Prop) [DecidableRel R] [DecidableRel H]
variable {k : ℕ}

/-! ### Configurations and the single-site-move graph -/

section Cfg

variable {n : ℕ} (Leg : (Fin n → Q) → Prop) [DecidablePred Leg]

/-- Legal configurations. -/
abbrev Cfg := {x : Fin n → Q // Leg x}

/-- Single-site-move adjacency: exactly one site changes, by an allowed move. -/
def Adj (x y : Cfg Leg) : Prop :=
  (univ.filter (fun j => x.1 j ≠ y.1 j)).card = 1 ∧ ∀ j, x.1 j ≠ y.1 j → H (x.1 j) (y.1 j)

instance : DecidableRel (Adj H Leg) := fun _ _ => by unfold Adj; infer_instance

/-- The adjacency matrix of the configuration graph. -/
def adjMat : Matrix (Cfg Leg) (Cfg Leg) ℤ := APEX.PXP.relMat (Adj H Leg)

end Cfg

/-! ### Arrays of trajectories -/

/-- Pairwise disjoint flip sets. -/
def PD {n : ℕ} (a : Fin n → Traj Q k) : Prop :=
  ∀ i j, i ≠ j → Disjoint (flips (a i)) (flips (a j))

/-- Union of the flip sets. -/
def U {n : ℕ} (a : Fin n → Traj Q k) : Finset (Fin k) := univ.biUnion (fun i => flips (a i))

/-- All trajectories use allowed moves. -/
def AllOk {n : ℕ} (a : Fin n → Traj Q k) : Prop := ∀ i, Ok H (a i)

/-- Open-chain compatibility of neighbours. -/
def CC {n : ℕ} (a : Fin n → Traj Q k) : Prop :=
  ∀ i : Fin n, ∀ h : i.val + 1 < n, Compat R (a i) (a ⟨i.val + 1, h⟩)

instance {n : ℕ} (a : Fin n → Traj Q k) : Decidable (PD a) := by unfold PD; infer_instance
instance {n : ℕ} (a : Fin n → Traj Q k) : Decidable (AllOk H a) := by
  unfold AllOk; infer_instance
instance {n : ℕ} (a : Fin n → Traj Q k) : Decidable (CC R a) := by unfold CC; infer_instance

lemma one_flip_iff {n : ℕ} (a : Fin n → Traj Q k) :
    (∀ t : Fin k, (univ.filter (fun j => a j t ≠ a j (finRotate k t))).card = 1) ↔
      PD a ∧ U a = univ := by
  have hm : ∀ j t, j ∈ univ.filter (fun j => a j t ≠ a j (finRotate k t)) ↔ t ∈ flips (a j) := by
    intro j t
    simp [mem_flips, ne_comm]
  constructor
  · intro h
    refine ⟨fun i j hij => ?_, ?_⟩
    · rw [disjoint_left]
      intro t hi hj
      obtain ⟨l, hl⟩ := card_eq_one.1 (h t)
      have hi' := (hm i t).2 hi
      have hj' := (hm j t).2 hj
      rw [hl, mem_singleton] at hi' hj'
      exact hij (hi'.trans hj'.symm)
    · refine eq_univ_of_forall (fun t => ?_)
      obtain ⟨l, hl⟩ := card_eq_one.1 (h t)
      have : l ∈ univ.filter (fun j => a j t ≠ a j (finRotate k t)) := by
        rw [hl]; exact mem_singleton_self l
      simp only [U, mem_biUnion, mem_univ, true_and]
      exact ⟨l, (hm l t).1 this⟩
  · rintro ⟨hPD, hU⟩ t
    have ht : t ∈ U a := by rw [hU]; exact mem_univ t
    simp only [U, mem_biUnion, mem_univ, true_and] at ht
    obtain ⟨l, hl⟩ := ht
    rw [card_eq_one]
    refine ⟨l, eq_singleton_iff_unique_mem.2 ⟨(hm l t).2 hl, ?_⟩⟩
    intro j hj
    by_contra hjl
    exact disjoint_left.1 (hPD j l hjl) ((hm j t).1 hj) hl

lemma ok_iff {n : ℕ} (a : Fin n → Traj Q k) :
    (∀ t : Fin k, ∀ j, a j t ≠ a j (finRotate k t) → H (a j t) (a j (finRotate k t))) ↔
      AllOk H a := by
  constructor
  · intro h j t ht; exact h t j (Ne.symm ht)
  · intro h t j ht; exact h j t (Ne.symm ht)

/-- Closed walks of length `k` in the configuration graph ↔ admissible trajectory arrays. -/
theorem card_walks_eq_card_arrays {n : ℕ} (Leg : (Fin n → Q) → Prop) [DecidablePred Leg] :
    (∑ c : Fin k → Cfg Leg, if ∀ t, Adj H Leg (c t) (c (finRotate k t)) then (1 : ℤ) else 0) =
      ∑ a : Fin n → Traj Q k,
        if PD a ∧ U a = univ ∧ AllOk H a ∧ (∀ t, Leg (fun j => a j t)) then 1 else 0 := by
  classical
  rw [← sum_filter, ← sum_filter]
  simp only [sum_const, nsmul_eq_mul, mul_one]
  congr 1
  refine card_bij (fun c _ => fun j t => (c t).1 j) ?_ ?_ ?_
  · intro c hc
    simp only [mem_filter, mem_univ, true_and] at hc ⊢
    have h1 := (one_flip_iff (k := k) (fun j t => (c t).1 j)).1 (fun t => (hc t).1)
    exact ⟨h1.1, h1.2, (ok_iff H (fun j t => (c t).1 j)).1 (fun t => (hc t).2),
      fun t => (c t).2⟩
  · intro c _ c' _ h
    funext t
    apply Subtype.ext
    funext j
    exact congrFun (congrFun h j) t
  · intro a ha
    simp only [mem_filter, mem_univ, true_and] at ha
    refine ⟨fun t => ⟨fun j => a j t, ha.2.2.2 t⟩, ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and]
    intro t
    exact ⟨(one_flip_iff a).2 ⟨ha.1, ha.2.1⟩ t, (ok_iff H a).2 ha.2.2.1 t⟩

/-- The trace of the `k`-th power of the adjacency matrix counts admissible arrays. -/
theorem trace_adjMat_pow [NeZero k] {n : ℕ} (Leg : (Fin n → Q) → Prop) [DecidablePred Leg] :
    Matrix.trace (adjMat H Leg ^ k) = ∑ a : Fin n → Traj Q k,
        if PD a ∧ U a = univ ∧ AllOk H a ∧ (∀ t, Leg (fun j => a j t)) then 1 else 0 := by
  rw [adjMat, APEX.PXP.trace_relMat_pow, card_walks_eq_card_arrays]

/-! ### `snoc` lemmas -/

lemma PD_snoc {n : ℕ} (b : Fin (n + 1) → Traj Q k) (x : Traj Q k) :
    PD (Fin.snoc b x : Fin (n + 2) → Traj Q k) ↔ PD b ∧ Disjoint (U b) (flips x) := by
  constructor
  · intro h
    refine ⟨fun i j hij => ?_, ?_⟩
    · have := h i.castSucc j.castSucc (fun e => hij (Fin.castSucc_injective _ e))
      simpa only [Fin.snoc_castSucc] using this
    · rw [U, disjoint_biUnion_left]
      intro i _
      have := h i.castSucc (Fin.last _) (Fin.castSucc_lt_last i).ne
      simpa only [Fin.snoc_castSucc, Fin.snoc_last] using this
  · rintro ⟨hb, hx⟩ i j hij
    have hx' : ∀ i, Disjoint (flips (b i)) (flips x) := by
      intro i
      rw [U, disjoint_biUnion_left] at hx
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

lemma CC_snoc {n : ℕ} (b : Fin (n + 1) → Traj Q k) (x : Traj Q k) :
    CC R (Fin.snoc b x : Fin (n + 2) → Traj Q k) ↔ CC R b ∧ Compat R (b (Fin.last n)) x := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, ?_⟩
    · have := h i.castSucc (by simp; omega)
      have e : (⟨i.castSucc.val + 1, by simp; omega⟩ : Fin (n + 2)) =
          Fin.castSucc ⟨i.val + 1, hi⟩ := by ext; simp
      rw [e, Fin.snoc_castSucc, Fin.snoc_castSucc] at this
      exact this
    · have := h (Fin.last n).castSucc (by simp)
      have e : (⟨(Fin.last n).castSucc.val + 1, by simp⟩ : Fin (n + 2)) = Fin.last (n + 1) := by
        ext; simp
      rw [e, Fin.snoc_castSucc, Fin.snoc_last] at this
      exact this
  · rintro ⟨hb, hx⟩ i hi
    by_cases hlt : i.val + 1 < n + 1
    · have e1 : i = Fin.castSucc ⟨i.val, by omega⟩ := by ext; simp
      have e2 : (⟨i.val + 1, hi⟩ : Fin (n + 2)) = Fin.castSucc ⟨i.val + 1, hlt⟩ := by ext; simp
      rw [e2, Fin.snoc_castSucc]
      conv => arg 2; rw [e1]
      rw [Fin.snoc_castSucc]
      exact hb ⟨i.val, by omega⟩ hlt
    · have e1 : i = Fin.castSucc (Fin.last n) := by ext; simp; omega
      have e2 : (⟨i.val + 1, hi⟩ : Fin (n + 2)) = Fin.last (n + 1) := by ext; simp; omega
      rw [e2, Fin.snoc_last]
      conv => arg 2; rw [e1]
      rw [Fin.snoc_castSucc]
      exact hx

lemma U_snoc {n : ℕ} (b : Fin (n + 1) → Traj Q k) (x : Traj Q k) :
    U (Fin.snoc b x : Fin (n + 2) → Traj Q k) = U b ∪ flips x := by
  ext t
  simp only [U, mem_biUnion, mem_univ, true_and, mem_union]
  constructor
  · rintro ⟨i, hi⟩
    induction i using Fin.lastCases with
    | last => rw [Fin.snoc_last] at hi; exact Or.inr hi
    | cast i => rw [Fin.snoc_castSucc] at hi; exact Or.inl ⟨i, hi⟩
  · rintro (⟨i, hi⟩ | hi)
    · exact ⟨i.castSucc, by rw [Fin.snoc_castSucc]; exact hi⟩
    · exact ⟨Fin.last _, by rw [Fin.snoc_last]; exact hi⟩

lemma AllOk_snoc {n : ℕ} (b : Fin (n + 1) → Traj Q k) (x : Traj Q k) :
    AllOk H (Fin.snoc b x : Fin (n + 2) → Traj Q k) ↔ AllOk H b ∧ Ok H x := by
  constructor
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · have := h i.castSucc; rwa [Fin.snoc_castSucc] at this
    · have := h (Fin.last _); rwa [Fin.snoc_last] at this
  · rintro ⟨hb, hx⟩ i
    induction i using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact hx
    | cast i => rw [Fin.snoc_castSucc]; exact hb i

lemma snoc_zero {n : ℕ} (b : Fin (n + 1) → Traj Q k) (x : Traj Q k) :
    (Fin.snoc b x : Fin (n + 2) → Traj Q k) 0 = b 0 := by
  rw [← Fin.castSucc_zero, Fin.snoc_castSucc]

lemma disj_union_iff (S f F : Finset (Fin k)) :
    (Disjoint S f ∧ S ∪ f = F) ↔ (f ⊆ F ∧ S = F \ f) := by
  constructor
  · rintro ⟨hd, rfl⟩
    refine ⟨subset_union_right, ?_⟩
    rw [union_sdiff_right, sdiff_eq_self_of_disjoint hd]
  · rintro ⟨hs, rfl⟩
    exact ⟨sdiff_disjoint, sdiff_union_of_subset hs⟩

/-! ### The transfer recursion counts arrays -/

/-- Weighted number of admissible open-chain arrays of length `n+1` with flip-set union `F`
ending in `β`. -/
def count (w : Traj Q k → ℤ) (n : ℕ) (β : Traj Q k) (F : Finset (Fin k)) : ℤ :=
  ∑ a : Fin (n + 1) → Traj Q k,
    if PD a ∧ CC R a ∧ AllOk H a ∧ U a = F ∧ a (Fin.last n) = β then w (a 0) else 0

theorem g_succ_eq_count (w : Traj Q k → ℤ) :
    ∀ (n : ℕ) (β : Traj Q k) (F : Finset (Fin k)), g R H w (n + 1) β F = count R H w n β F
  | 0, β, F => by
    unfold count
    rw [sum_eq_single (fun _ => β)]
    · simp only [g, true_and, ite_self, sum_const_zero, add_zero]
      have hPD : PD (fun _ : Fin 1 => β) := fun i j hij => absurd (Subsingleton.elim i j) hij
      have hCC : CC R (fun _ : Fin 1 => β) := fun i hi => by omega
      have hU : U (fun _ : Fin 1 => β) = flips β := by simp [U]
      have hOk : AllOk H (fun _ : Fin 1 => β) ↔ Ok H β := ⟨fun h => h 0, fun h _ => h⟩
      simp only [hPD, hCC, hU, hOk, true_and, and_true]
      by_cases h : flips β ⊆ F
      · by_cases ho : Ok H β
        · rw [if_pos ⟨h, ho⟩]
          by_cases h' : F \ flips β = ∅
          · have hF : flips β = F := Subset.antisymm h (sdiff_eq_empty_iff_subset.1 h')
            rw [if_pos h', if_pos ⟨ho, hF⟩]
          · rw [if_neg h', if_neg]
            rintro ⟨-, rfl⟩; simp at h'
        · rw [if_neg (fun hh => ho hh.2), if_neg (fun hh => ho hh.1)]
      · rw [if_neg (fun hh => h hh.1), if_neg]
        rintro ⟨-, rfl⟩; exact h (Subset.refl _)
    · intro a _ ha
      rw [if_neg]
      rintro ⟨-, -, -, -, hl⟩
      exact ha (funext fun t => by rw [Fin.fin_one_eq_zero t]; exact hl)
    · simp
  | n + 1, β', F' => by
    have ih := g_succ_eq_count w n
    have hR : count R H w (n + 1) β' F' = ∑ v : Fin (n + 1) → Traj Q k,
        if (PD v ∧ Disjoint (U v) (flips β')) ∧ (CC R v ∧ Compat R (v (Fin.last n)) β') ∧
          (AllOk H v ∧ Ok H β') ∧ U v ∪ flips β' = F' then w (v 0) else 0 := by
      unfold count
      rw [APEX.PXP.sum_snoc (α := Traj Q k) (n := n + 1), sum_eq_single β']
      · refine sum_congr rfl (fun v _ => ?_)
        rw [snoc_zero]
        refine if_congr ?_ rfl rfl
        rw [PD_snoc, CC_snoc, AllOk_snoc, U_snoc, Fin.snoc_last]
        simp only [and_true]
      · intro x _ hx
        refine sum_eq_zero (fun v _ => ?_)
        rw [Fin.snoc_last, if_neg]
        rintro ⟨-, -, -, -, h⟩
        exact hx h
      · simp
    rw [hR, g]
    simp only [show n + 1 ≠ 0 from by omega, false_and, if_false, zero_add]
    by_cases hs : flips β' ⊆ F' ∧ Ok H β'
    · rw [if_pos hs]
      simp_rw [ih]
      unfold count
      have e1 : ∀ β : Traj Q k, (if Compat R β β' then ∑ a : Fin (n + 1) → Traj Q k,
          (if PD a ∧ CC R a ∧ AllOk H a ∧ U a = F' \ flips β' ∧ a (Fin.last n) = β
            then w (a 0) else 0) else 0) =
          ∑ a : Fin (n + 1) → Traj Q k, (if Compat R β β' ∧ PD a ∧ CC R a ∧ AllOk H a ∧
            U a = F' \ flips β' ∧ a (Fin.last n) = β then w (a 0) else 0) := by
        intro β
        split_ifs with hc
        · refine sum_congr rfl (fun a _ => ?_)
          simp [hc]
        · simp [hc]
      simp_rw [e1]
      rw [sum_comm]
      refine sum_congr rfl (fun v _ => ?_)
      rw [sum_eq_single (v (Fin.last n))]
      · refine if_congr ?_ rfl rfl
        have := disj_union_iff (U v) (flips β') F'
        constructor
        · rintro ⟨h4, h1, h3, h6, h5, -⟩
          have := this.2 ⟨hs.1, h5⟩
          exact ⟨⟨h1, this.1⟩, ⟨h3, h4⟩, ⟨h6, hs.2⟩, this.2⟩
        · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h6, -⟩, h5⟩
          exact ⟨h4, h1, h3, h6, (this.1 ⟨h2, h5⟩).2, rfl⟩
      · intro β _ hβ
        rw [if_neg]
        rintro ⟨-, -, -, -, -, h⟩
        exact hβ h.symm
      · simp
    · rw [if_neg hs]
      symm
      refine sum_eq_zero (fun v _ => ?_)
      rw [if_neg]
      rintro ⟨⟨-, h2⟩, -, ⟨-, h7⟩, h5⟩
      exact hs ⟨((disj_union_iff _ _ _).1 ⟨h2, h5⟩).1, h7⟩

end APEX.Transfer.Universal

