import APEX.AKLT.GapRing
import APEX.AKLT.GroundSpace

/-!
# The periodic AKLT ground space is one-dimensional

For the periodic spin-1 AKLT chain `Hring N = Σ_{j ∈ ℤ_N} P₂(j, j+1)` (`APEX.AKLT.Gap.Hring`):
* `wrap_alg` (two-site algebra): if `tr(K_{ab}(B) A_c) = 0` for all `a, b, c`, where
  `K_{ab}(B) = Σ_z P₂[(a,b),z] A_{z₁} B A_{z₂}`, then `B` is a scalar matrix.
* `bond_wrap_B`: the wrap-around bond on a valence-bond state `ψ_B` of `m+2` sites is
  `σ ↦ tr(K_{σ_{m+1} σ₀}(B) · A_{σ₁}⋯A_{σ_m})`; `wrap_scalar`: if it vanishes and `m ≥ 1`, `B` is
  scalar (for `m ≥ 2` via injectivity of the `m`-site valence-bond map, for `m = 1` directly).
* `ring_bonds_of_ker`: a zero-energy state of the ring is killed by every ring bond.
* `ring_ker_eq`: **for every `N ≥ 3`, `ker (Hring N) = span {Ω}`**, `Ω(σ) = tr(A_{σ₀}⋯A_{σ_{N−1}})`
  (the ring kernel lies in the open-chain kernel `= range mps` by
  `APEX.AKLT.GroundSpace.mem_range_of_bonds`, and the wrap-around bond forces `B ∝ 1`);
* `finrank_ring_ker`: `dim ker (Hring N) = 1` for every `N ≥ 3`.
(For `N = 2` the two ring bonds coincide and the kernel is 4-dimensional, so `N ≥ 3` is sharp.)
-/

namespace APEX.AKLT.Gap

open APEX.AKLT.Chain APEX.AKLT.GroundSpace BigOperators Fin.CommRing

/-- The wrap-around bond condition on a boundary matrix: `K_{ab}(B) = Σ_z P₂[(a,b),z] A_{z₁} B A_{z₂}`. -/
noncomputable def Kw (B : Matrix (Fin 2) (Fin 2) ℝ) (a b : Fin 3) : Matrix (Fin 2) (Fin 2) ℝ :=
  ∑ z : Fin 3 × Fin 3, P (a, b) z • (Ar z.1 * B * Ar z.2)

/-- Two-site algebra: if `tr(K_{ab}(B) A_c) = 0` for all `a, b, c` then `B` is scalar. -/
theorem wrap_alg (B : Matrix (Fin 2) (Fin 2) ℝ)
    (h : ∀ a b c : Fin 3, Matrix.trace (Kw B a b * Ar c) = 0) : B = B 1 1 • 1 := by
  rw [Matrix.eta_fin_two B] at h ⊢
  have h000 := h 0 0 0; have h001 := h 0 0 1; have h002 := h 0 0 2
  have h110 := h 1 1 0; have h111 := h 1 1 1; have h112 := h 1 1 2
  have h220 := h 2 2 0; have h221 := h 2 2 1; have h222 := h 2 2 2
  simp only [Kw, Fintype.sum_prod_type, Fin.sum_univ_three, P_eq]
    at h000 h001 h002 h110 h111 h112 h220 h221 h222
  simp [tab, Ar0, Ar1, Ar2, Matrix.smul_of, Matrix.of_add_of,
    Matrix.trace_fin_two_of]
    at h000 h001 h002 h110 h111 h112 h220 h221 h222
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- The wrap-around bond on a general valence-bond state:
`P₂(m+1, 0) ψ_B (σ) = tr(K_{σ_{m+1} σ₀}(B) · A_{σ₁} ⋯ A_{σ_m})`. -/
lemma bond_wrap_B {m : ℕ} (B : Matrix (Fin 2) (Fin 2) ℝ) (σ : Cfg (m + 2)) :
    bond (Fin.last (m + 1)) 0 (mps (m + 2) B) σ =
      Matrix.trace (Kw B (σ (Fin.last (m + 1))) (σ 0) *
        (List.ofFn fun i : Fin m => Ar (σ i.castSucc.succ)).prod) := by
  set Mid := (List.ofFn fun i : Fin m => Ar (σ i.castSucc.succ)).prod
  have hne : (Fin.last (m + 1) : Fin (m + 2)) ≠ 0 := by simp [Fin.ext_iff]
  have hsplit : ∀ z, amp (upd2 σ (Fin.last (m + 1)) 0 z) = Ar z.2 * Mid * Ar z.1 := by
    intro z
    have hm : (List.ofFn fun i : Fin m => Ar (upd2 σ (Fin.last (m + 1)) 0 z i.castSucc.succ)) =
        List.ofFn fun i : Fin m => Ar (σ i.castSucc.succ) := by
      congr 1; funext i
      rw [upd2_apply_ne σ z (by simp [Fin.ext_iff]; omega) (Fin.succ_ne_zero _)]
    rw [amp_ends, upd2_k hne, upd2_k', hm]
  simp only [bond, mps, LinearMap.coe_mk, AddHom.coe_mk, hsplit, Kw]
  simp only [Finset.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 1
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- The configuration `(b, τ₀, …, τ_{m−1}, a)`. -/
def wcfg {m : ℕ} (b : Fin 3) (τ : Cfg m) (a : Fin 3) : Cfg (m + 2) :=
  Fin.cons b (Fin.snoc τ a : Fin (m + 1) → Fin 3)

lemma wcfg_zero {m : ℕ} (b : Fin 3) (τ : Cfg m) (a : Fin 3) : wcfg b τ a 0 = b := by
  simp [wcfg]
lemma wcfg_last {m : ℕ} (b : Fin 3) (τ : Cfg m) (a : Fin 3) :
    wcfg b τ a (Fin.last (m + 1)) = a := by
  rw [← Fin.succ_last]; simp [wcfg]
lemma wcfg_mid {m : ℕ} (b : Fin 3) (τ : Cfg m) (a : Fin 3) (i : Fin m) :
    wcfg b τ a i.castSucc.succ = τ i := by
  simp [wcfg]

/-- If the wrap-around bond kills `ψ_B` then `tr(K_{ab}(B) A_{τ₀}⋯A_{τ_{m−1}}) = 0`. -/
lemma wrap_trace {m : ℕ} (B : Matrix (Fin 2) (Fin 2) ℝ)
    (h : bond (Fin.last (m + 1)) 0 (mps (m + 2) B) = 0) (a b : Fin 3) (τ : Cfg m) :
    Matrix.trace (Kw B a b * amp τ) = 0 := by
  have := congrFun h (wcfg b τ a)
  rw [bond_wrap_B, wcfg_last, wcfg_zero] at this
  simpa [amp, wcfg_mid] using this

/-- If the wrap-around bond kills `ψ_B` (chain of `m + 2 ≥ 3` sites), `B` is scalar. -/
theorem wrap_scalar {m : ℕ} (hm : 1 ≤ m) (B : Matrix (Fin 2) (Fin 2) ℝ)
    (h : bond (Fin.last (m + 1)) 0 (mps (m + 2) B) = 0) : B = B 1 1 • 1 := by
  apply wrap_alg
  intro a b c
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · obtain rfl : m = 1 := by omega
    have := wrap_trace B h a b (fun _ => c)
    simpa [amp] using this
  · have hK : Kw B a b = 0 := by
      apply mps_injective hm2
      rw [map_zero]; funext τ
      simpa [mps] using wrap_trace B h a b τ
    simp [hK]

variable {N : ℕ} [NeZero N]

/-- Ring Hamiltonian zero-energy states are killed by every ring bond (frustration-freeness). -/
lemma ring_bonds_of_ker (hN : 2 ≤ N) (ψ : St N) (h : Hring N ψ = 0) (j : Fin N) :
    bond j (j + 1) ψ = 0 := by
  have o1 : (1 : Fin N) ≠ 0 := by
    simpa using natc_ne_zero (N := N) 1 (by norm_num) (by omega)
  have hjj : ∀ j : Fin N, j ≠ j + 1 := fun j h => o1 (by linear_combination -h)
  have h0 : inner ψ (Hring N ψ) = 0 := by rw [h]; simp [inner]
  rw [Hring_apply, inner_sum] at h0
  have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => by
    rw [inner_bond (hjj k)]; exact inner_self_nonneg _)).1 h0 j (Finset.mem_univ _)
  rw [inner_bond (hjj j)] at hk
  funext σ
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun σ _ => mul_self_nonneg _)).1 hk σ
    (Finset.mem_univ _)
  simpa using this

/-- The periodic valence-bond state is a ground state for every `N ≥ 2`. -/
lemma ring_mps_bond (hN : 2 ≤ N) (j : Fin N) : bond j (j + 1) (mps N 1) = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  by_cases hj : j = Fin.last (m + 1)
  · subst hj
    have : (Fin.last (m + 1) : Fin (m + 2)) + 1 = 0 := Fin.last_add_one _
    rw [this]; exact bond_wrap
  · have := bond_mps (L := m + 2) ⟨j.val, by have := Fin.val_lt_last hj; simp at this; omega⟩ 1
    have e1 : site (L := m + 2) ⟨j.val, by have := Fin.val_lt_last hj; simp at this; omega⟩ = j :=
      Fin.ext rfl
    have e2 : site' (L := m + 2) ⟨j.val, by have := Fin.val_lt_last hj; simp at this; omega⟩ =
        j + 1 := by
      apply Fin.ext
      rw [Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.2 hj)]; rfl
    rwa [e1, e2] at this

/-- **Periodic ground space.** For every `N ≥ 3` the kernel of the periodic AKLT Hamiltonian is
exactly the line spanned by the valence-bond state `Ω(σ) = tr(A_{σ₀} ⋯ A_{σ_{N−1}})`. -/
theorem ring_ker_eq (hN : 3 ≤ N) : LinearMap.ker (Hring N) = Submodule.span ℝ {mps N 1} := by
  apply le_antisymm
  · intro ψ hψ
    rw [LinearMap.mem_ker] at hψ
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
    have hb := ring_bonds_of_ker (by omega) ψ hψ
    obtain ⟨B, hB⟩ := mem_range_of_bonds m ψ (fun k => by
      have e1 : site k = (⟨k.val, by have := k.isLt; omega⟩ : Fin (m + 2)) := rfl
      have hlt : (⟨k.val, by have := k.isLt; omega⟩ : Fin (m + 2)) ≠ Fin.last (m + 1) := by
        have := k.isLt; simp [Fin.ext_iff]; omega
      have e2 : site' k = (⟨k.val, by have := k.isLt; omega⟩ : Fin (m + 2)) + 1 := by
        apply Fin.ext
        rw [Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.2 hlt)]; rfl
      rw [e1, e2]; exact hb _)
    have hw := hb (Fin.last (m + 1))
    rw [Fin.last_add_one, ← hB] at hw
    have hs := wrap_scalar (by omega) B hw
    rw [Submodule.mem_span_singleton]
    refine ⟨B 1 1, ?_⟩
    rw [← hB, ← map_smul]; exact congrArg _ hs.symm
  · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe, LinearMap.mem_ker,
      Hring_apply]
    exact Finset.sum_eq_zero fun j _ => ring_mps_bond (by omega) j

/-- **The periodic AKLT ground space is one-dimensional for every `N ≥ 3`.** -/
theorem finrank_ring_ker (hN : 3 ≤ N) : Module.finrank ℝ (LinearMap.ker (Hring N)) = 1 := by
  rw [ring_ker_eq hN]
  apply finrank_span_singleton
  intro h
  have := mps_injective (L := N) (by omega) (h.trans (map_zero (mps N)).symm)
  exact one_ne_zero this

end APEX.AKLT.Gap

