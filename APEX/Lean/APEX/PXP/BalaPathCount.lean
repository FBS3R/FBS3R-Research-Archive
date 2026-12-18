import APEX.PXP.BalaFirstCut
import APEX.PXP.BalaCutParity

namespace APEX.PXP.BalaFirstCut
open Finset BalaCutRealization BalaDescentCuts

def cutPosition (n : ℕ) : Fin n ↪ ℕ :=
  ⟨fun i => i.val+1, fun _ _ h => Fin.ext (Nat.add_right_cancel h)⟩

theorem pathWeight_cutLengths {n : ℕ} (t : Finset (Fin n)) :
    pathWeight 0 (n+1) (t.map (cutPosition n)) =
      (∏ i, ((cutLengths t i).factorial : ℚ))⁻¹ := by
  let s := t.map (cutPosition n)
  have hc : s.card = t.card := card_map _
  have E : (⇑(s.orderEmbOfFin hc)) = fun i => (t.orderEmbOfFin rfl i).val+1 := by
    symm
    apply orderEmbOfFin_unique hc
    · intro i
      exact mem_map.mpr ⟨_,orderEmbOfFin_mem _ _ _, rfl⟩
    · exact fun _ _ h => Nat.succ_lt_succ ((t.orderEmbOfFin rfl).strictMono h)
  let c : Fin (t.card+1) ≃ Fin (s.card+1) := finCongr (by omega)
  have G (j : Fin (t.card+1+1)) :
      pathEnd 0 (n+1) s (Fin.cast (by omega) j) = cutEnd t j := by
    refine Fin.cases ?_ (fun u => ?_) j
    · rfl
    · refine Fin.lastCases ?_ (fun i => ?_) u
      · have I : Fin.cast (by omega) (Fin.last t.card).succ = (Fin.last s.card).succ :=
          Fin.ext (congrArg (· + 1) hc.symm)
        rw [I]
        simp only [pathEnd, cutEnd, Fin.cons_succ, Fin.snoc_last]
      · have I : Fin.cast (by omega) i.castSucc.succ =
            (Fin.cast hc.symm i).castSucc.succ := Fin.ext rfl
        rw [I]
        simp only [pathEnd, cutEnd, Fin.cons_succ, Fin.snoc_castSucc]
        calc
          s.orderEmbOfFin rfl (Fin.cast hc.symm i) = s.orderEmbOfFin hc i := orderEmbOfFin_eq_orderEmbOfFin_iff.2 rfl
          _ = _ := congrFun E i
  change pathWeight 0 (n+1) s = _
  unfold pathWeight
  rw [← Finset.prod_inv_distrib]
  symm
  apply Fintype.prod_equiv c
  intro i
  have H (j : Fin (t.card+1+1)) := G j
  have I : (c i).succ = Fin.cast (by omega) i.succ := Fin.ext rfl
  have J : (c i).castSucc = Fin.cast (by omega) i.castSucc := Fin.ext rfl
  rw [I,J,H,H]
  rfl

theorem pathSum_map {n : ℕ} (D : Finset (Fin n)) :
    pathSum 0 (n+1) (D.map (cutPosition n)) =
      ∑ t ∈ D.powerset, (-1 : ℚ)^t.card * (∏ i, ((cutLengths t i).factorial : ℚ))⁻¹ := by
  unfold pathSum
  symm
  apply Finset.sum_bij (fun t _ => t.map (cutPosition n))
  · intro t h
    exact mem_powerset.mpr (map_subset_map.mpr (mem_powerset.mp h))
  · intro t _ u _ h
    exact map_injective _ h
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := subset_map_iff.mp (mem_powerset.mp ht)
    exact ⟨u,mem_powerset.mpr hu,rfl⟩
  · intro t _
    rw [card_map, pathWeight_cutLengths]

theorem bala_permutation_pathSum (n : ℕ) :
    (permutationCount n : ℚ) / (4*n+3).factorial =
      pathSum 0 (4*n+3) ((balaCuts n).map (cutPosition (4*n+2))) := by
  rw [show 4*n+3 = (4*n+2)+1 by omega, pathSum_map]
  unfold permutationCount
  rw [exact_descent_egf_coefficient]
  apply Finset.sum_bij (fun t _ => balaCuts n \ t)
  · intro t _
    exact mem_powerset.mpr sdiff_subset
  · intro t ht u hu h
    have H (w : Finset _) (hw : w ∈ (balaCuts n).powerset) :
        balaCuts n \ (balaCuts n \ w) = w := by
      rw [Finset.sdiff_sdiff_eq_self (mem_powerset.mp hw)]
    rw [← H t ht, ← H u hu, h]
  · intro t ht
    refine ⟨balaCuts n \ t, mem_powerset.mpr sdiff_subset, ?_⟩
    exact Finset.sdiff_sdiff_eq_self (mem_powerset.mp ht)
  · intro t ht
    rw [balaCuts_sign n t (mem_powerset.mp ht)]

#print axioms bala_permutation_pathSum
end APEX.PXP.BalaFirstCut

namespace APEX.PXP.BalaFirstCut
open Finset

def translateCut (k : ℕ) : ℕ ↪ ℕ :=
  ⟨fun b => k+b, fun _ _ h => Nat.add_left_cancel h⟩

theorem pathWeight_translate (k a z : ℕ) (s : Finset ℕ) :
    pathWeight (k+a) (k+z) (s.map (translateCut k)) = pathWeight a z s := by
  let t := s.map (translateCut k)
  have hc : t.card = s.card := card_map _
  have E : (⇑(t.orderEmbOfFin hc)) = fun i => k+s.orderEmbOfFin rfl i := by
    symm
    apply orderEmbOfFin_unique hc
    · intro i
      exact mem_map.mpr ⟨_,orderEmbOfFin_mem _ _ _, rfl⟩
    · exact fun _ _ h => Nat.add_lt_add_left ((s.orderEmbOfFin rfl).strictMono h) _
  let c : Fin (s.card+1) ≃ Fin (t.card+1) := finCongr (by omega)
  have G (j : Fin (s.card+1+1)) :
      pathEnd (k+a) (k+z) t (Fin.cast (by omega) j) = k+pathEnd a z s j := by
    refine Fin.cases ?_ (fun u => ?_) j
    · rfl
    · refine Fin.lastCases ?_ (fun i => ?_) u
      · have I : Fin.cast (by omega) (Fin.last s.card).succ = (Fin.last t.card).succ :=
          Fin.ext (congrArg (· + 1) hc.symm)
        rw [I]
        simp only [pathEnd, Fin.cons_succ, Fin.snoc_last]
      · have I : Fin.cast (by omega) i.castSucc.succ =
            (Fin.cast hc.symm i).castSucc.succ := Fin.ext rfl
        rw [I]
        simp only [pathEnd, Fin.cons_succ, Fin.snoc_castSucc]
        calc
          t.orderEmbOfFin rfl (Fin.cast hc.symm i) = t.orderEmbOfFin hc i :=
            orderEmbOfFin_eq_orderEmbOfFin_iff.2 rfl
          _ = _ := congrFun E i
  change pathWeight (k+a) (k+z) t = _
  unfold pathWeight
  symm
  apply Fintype.prod_equiv c
  intro i
  have I : (c i).succ = Fin.cast (by omega) i.succ := Fin.ext rfl
  have J : (c i).castSucc = Fin.cast (by omega) i.castSucc := Fin.ext rfl
  rw [I,J,G,G,Nat.add_sub_add_left]

theorem pathSum_translate (k a z : ℕ) (s : Finset ℕ) :
    pathSum (k+a) (k+z) (s.map (translateCut k)) = pathSum a z s := by
  unfold pathSum
  symm
  apply Finset.sum_bij (fun t _ => t.map (translateCut k))
  · intro t h
    exact mem_powerset.mpr (map_subset_map.mpr (mem_powerset.mp h))
  · intro t _ u _ h
    exact map_injective _ h
  · intro t ht
    obtain ⟨u, hu, rfl⟩ := subset_map_iff.mp (mem_powerset.mp ht)
    exact ⟨u,mem_powerset.mpr hu,rfl⟩
  · intro t _
    rw [card_map, pathWeight_translate]

#print axioms pathSum_translate
end APEX.PXP.BalaFirstCut
