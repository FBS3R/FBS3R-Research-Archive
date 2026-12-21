import APEX.PXP.BalaContiguousWeights
import Mathlib.Order.Fin.Tuple

namespace APEX.PXP.BalaCutRealization
open Finset BalaContiguousWeights

variable {b n : ℕ}

def lengths (e : Fin (b+1) → ℕ) (i : Fin b) := e i.succ - e i.castSucc

theorem prefix_sum (e : Fin (b+1) → ℕ) (he : Monotone e) (h0 : e 0 = 0)
    (j : Fin (b+1)) :
    ∑ i : Fin j.val, lengths e (Fin.castLE (by omega) i) = e j := by
  induction j using Fin.induction with
  | zero =>
    change (∑ i : Fin 0, lengths e (Fin.castLE (Nat.zero_le b) i)) = e 0
    simp [h0]
  | succ j ih =>
    change (∑ i : Fin (j.val+1), lengths e (Fin.castLE j.isLt i)) = e j.succ
    rw [Fin.sum_univ_castSucc]
    have hsum : (∑ i : Fin j.val, lengths e (Fin.castLE (by omega) i)) = e j.castSucc := ih
    change (∑ i : Fin j.val, lengths e (Fin.castLE (by omega) i)) +
      lengths e j = e j.succ
    rw [hsum]
    exact Nat.add_sub_of_le (he (show j.castSucc ≤ j.succ from Nat.le_succ _))

theorem total (e : Fin (b+1) → ℕ) (he : Monotone e) (h0 : e 0 = 0) :
    ∑ i, lengths e i = e (Fin.last b) := by
  simpa using prefix_sum e he h0 (Fin.last b)

theorem boundary_iff_endpoint (e : Fin (b+1) → ℕ) (he : StrictMono e) (h0 : e 0 = 0)
    (hl : e (Fin.last b) = n+1) (j : Fin n) :
    j ∈ boundary (lengths e) ((total e he.monotone h0).trans hl) ↔
      ∃ k : Fin (b+1), e k = j.val + 1 := by
  classical
  let hd := (total e he.monotone h0).trans hl
  have P (i : Fin b) (x : Fin (lengths e i)) :
      (positions (lengths e) hd ⟨i,x⟩).val = e i.castSucc + x.val := by
    rw [positions_val]
    exact congrArg (· + x.val) (prefix_sum e he.monotone h0 i.castSucc)
  change j ∈ boundary (lengths e) hd ↔ _
  simp only [boundary, mem_filter, mem_univ, true_and]
  constructor
  · intro hm
    obtain ⟨⟨i,x⟩, hx⟩ := (positions (lengths e) hd).surjective j.castSucc
    have Hx := congrArg Fin.val hx
    simp only [P, Fin.val_castSucc] at Hx
    have X := x.isLt
    change x.val < e i.succ - e i.castSucc at X
    by_cases h : x.val + 1 < lengths e i
    · let y : Fin (lengths e i) := ⟨x.val+1,h⟩
      have hy : positions (lengths e) hd ⟨i,y⟩ = j.succ := by
        apply Fin.ext
        rw [P, Fin.val_succ]
        exact congrArg (· + 1) Hx
      exact False.elim (hm ⟨i,x,y,hx,hy⟩)
    · refine ⟨i.succ, ?_⟩
      unfold lengths at h
      omega
  · rintro ⟨k,hk⟩ ⟨i,x,y,hx,hy⟩
    have Hx := congrArg Fin.val hx
    have Hy := congrArg Fin.val hy
    simp only [P, Fin.val_castSucc, Fin.val_succ] at Hx Hy
    have Y := y.isLt
    change y.val < e i.succ - e i.castSucc at Y
    have hs : e i.castSucc < e k := by omega
    have ht : e k < e i.succ := by omega
    have I := he.lt_iff_lt.mp hs
    have J := he.lt_iff_lt.mp ht
    change i.val < k.val at I
    change k.val < i.val+1 at J
    omega

noncomputable def cutEnd (t : Finset (Fin n)) : Fin (t.card + 1 + 1) → ℕ :=
  Fin.cons 0 (Fin.snoc (fun i => (t.orderIsoOfFin rfl i).val.val + 1) (n+1))

theorem cutEnd_strict (t : Finset (Fin n)) : StrictMono (cutEnd t) := by
  unfold cutEnd
  rw [Fin.strictMono_cons]
  constructor
  · intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp
    · simp
  · intro x y hxy
    revert hxy
    refine Fin.lastCases ?_ (fun j => ?_) y
    · refine Fin.lastCases ?_ (fun i => ?_) x
      · simp
      · intro _
        rw [Fin.snoc_castSucc, Fin.snoc_last]
        exact Nat.succ_lt_succ (t.orderIsoOfFin rfl i).val.isLt
    · refine Fin.lastCases ?_ (fun i => ?_) x
      · intro h
        exact False.elim ((not_lt_of_ge (Fin.le_last _)) h)
      · intro h
        simp only [Fin.snoc_castSucc]
        exact Nat.succ_lt_succ
          ((t.orderIsoOfFin rfl).strictMono (Fin.castSucc_lt_castSucc_iff.mp h))

theorem cutEnd_last (t : Finset (Fin n)) :
    cutEnd t (Fin.last (t.card + 1)) = n+1 := by
  change cutEnd t (Fin.last t.card).succ = _
  simp [cutEnd]

noncomputable def cutLengths (t : Finset (Fin n)) : Fin (t.card+1) → ℕ := lengths (cutEnd t)

theorem cutLengths_total (t : Finset (Fin n)) :
    ∑ i, cutLengths t i = n+1 :=
  (total _ (cutEnd_strict t).monotone rfl).trans (cutEnd_last t)

theorem cutLengths_boundary (t : Finset (Fin n)) :
    boundary (cutLengths t) (cutLengths_total t) = t := by
  ext j
  unfold cutLengths
  rw [boundary_iff_endpoint (cutEnd t) (cutEnd_strict t) rfl (cutEnd_last t)]
  constructor
  · rintro ⟨k,hk⟩
    revert hk
    refine Fin.cases ?_ (fun s => ?_) k
    · simp [cutEnd]
    · refine Fin.lastCases ?_ (fun i => ?_) s
      · simp [cutEnd]
        omega
      · simp only [cutEnd, Fin.cons_succ, Fin.snoc_castSucc, Nat.add_right_cancel_iff]
        intro hi
        have h : (t.orderIsoOfFin rfl i).val = j := Fin.ext hi
        rw [← h]
        exact (t.orderIsoOfFin rfl i).property
  · intro hj
    obtain ⟨i,hi⟩ := (t.orderIsoOfFin rfl).surjective ⟨j,hj⟩
    refine ⟨i.castSucc.succ, ?_⟩
    simp only [cutEnd, Fin.cons_succ, Fin.snoc_castSucc, hi]

theorem arbitrary_cut_weight (t : Finset (Fin n)) :
    (Nat.card {σ : Equiv.Perm (Fin (n+1)) // BalaDescentCuts.descentSet σ ⊆ t} : ℚ) /
      (n+1).factorial = (∏ i, ((cutLengths t i).factorial : ℚ))⁻¹ := by
  simpa only [cutLengths_boundary] using contiguous_block_weight (cutLengths t) (cutLengths_total t)

theorem filter_cut_weight (t : Finset (Fin n)) :
    ((univ.filter (fun σ : Equiv.Perm (Fin (n+1)) =>
      BalaDescentCuts.descentSet σ ⊆ t)).card : ℚ) / (n+1).factorial =
      (∏ i, ((cutLengths t i).factorial : ℚ))⁻¹ := by
  classical
  simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype] using arbitrary_cut_weight t

/-- Inclusion-exclusion for any exact descent signature, with all block weights
evaluated explicitly. The index is the subset of omitted cuts. -/
theorem exact_descent_egf_coefficient (D : Finset (Fin n)) :
    ((univ.filter (fun σ : Equiv.Perm (Fin (n+1)) =>
      BalaDescentCuts.descentSet σ = D)).card : ℚ) / (n+1).factorial =
      ∑ t ∈ D.powerset, (-1 : ℚ)^t.card *
        (∏ i, ((cutLengths (D \ t) i).factorial : ℚ))⁻¹ := by
  classical
  have H := congrArg (fun z : ℤ => (z : ℚ))
    (BalaDescentCuts.exact_card_cut_sum BalaDescentCuts.descentSet D)
  push_cast at H
  rw [H]
  simp only [div_eq_mul_inv, Finset.sum_mul, mul_assoc]
  simp only [← div_eq_mul_inv]
  apply Finset.sum_congr rfl
  intro t _
  rw [filter_cut_weight, div_eq_mul_inv]

#print axioms exact_descent_egf_coefficient
#print axioms cutLengths_boundary
#print axioms arbitrary_cut_weight
#print axioms boundary_iff_endpoint
end APEX.PXP.BalaCutRealization
