import APEX.AKLT.GapKnabe
import APEX.AKLT.GapLocal
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.LinearCombination

/-!
# Uniform spectral gap of the periodic spin-1 AKLT chain (Knabe's criterion, `n = 4`)

Periodic chain of `N` spin-1 sites (`Fin N`, ring arithmetic mod `N`), bond projectors
`rbond j = P₂(j, j+1)` (the AKLT projector onto total spin 2 of sites `j, j+1`, from
`APEX.AKLT.Chain`), and `Hring N = Σ_{j ∈ ℤ_N} P₂(j, j+1)`.

## Proved (no `sorry`, no `native_decide`)
* `bond_comm`: bond projectors on disjoint site pairs commute.
* `ring_gap`: for every `N ≥ 5` and every `ψ ∈ ℝ^{3^N}`,
  `(1/10)·⟨ψ, H ψ⟩ ≤ ⟨H ψ, H ψ⟩`, i.e. `H² ≥ (1/10)·H` in the Loewner order.
  This is Knabe's theorem (`APEX.AKLT.Gap.knabe`, with blocks of three consecutive bonds,
  `r = 3`, `s = 2`) fed with the certified local gap `h₄² ≥ (2/5) h₄` (`APEX.AKLT.Gap.local_gap`):
  `c = (3·(2/5) − 1)/2 = 1/10`.
* `ring_spectrum`: consequently every eigenvalue `E` of `Hring N` (`N ≥ 5`) satisfies
  `E = 0 ∨ E ≥ 1/10`: the spectral gap above the ground energy `0` is at least `1/10`,
  uniformly in `N`.

* `ring_ground`: the periodic valence-bond state `Ω(σ) = tr(A_{σ₀} ⋯ A_{σ_{N−1}})` is nonzero
  and annihilated by every ring bond (the wrap-around bond via cyclicity of the trace), so
  `Hring N Ω = 0`: the ground energy is exactly `0`.

Together: for every `N ≥ 5` the periodic AKLT Hamiltonian has ground energy `0` and spectral gap
`≥ 1/10` (the true value is `≈ 0.350`).

## Not proved here
* The cases `N ≤ 4`; the dimension of the periodic ground space (expected: 1); sharper constants
  (larger `n` or the Gosset–Mozgunov criterion).
-/

namespace APEX.AKLT.Gap

open APEX.AKLT.Chain BigOperators Fin.CommRing

/-! ## Commutation of bonds on disjoint pairs (any chain) -/

section Comm
variable {L : ℕ}

lemma upd2_apply_ne (σ : Cfg L) {k k' l : Fin L} (z : Fin 3 × Fin 3) (h1 : l ≠ k) (h2 : l ≠ k') :
    upd2 σ k k' z l = σ l := by
  simp [upd2, h1, h2]

lemma upd2_comm (σ : Cfg L) {k k' l l' : Fin L} (z w : Fin 3 × Fin 3)
    (h1 : k ≠ l) (h2 : k ≠ l') (h3 : k' ≠ l) (h4 : k' ≠ l') :
    upd2 (upd2 σ k k' z) l l' w = upd2 (upd2 σ l l' w) k k' z := by
  funext j; simp only [upd2, Function.update_apply]
  split_ifs <;> subst_vars <;> simp_all

/-- Bond projectors acting on disjoint pairs of sites commute. -/
theorem bond_comm {k k' l l' : Fin L} (h1 : k ≠ l) (h2 : k ≠ l') (h3 : k' ≠ l) (h4 : k' ≠ l')
    (ψ : St L) : bond k k' (bond l l' ψ) = bond l l' (bond k k' ψ) := by
  funext σ
  simp only [bond, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun z _ => ?_
  rw [upd2_apply_ne σ z (Ne.symm h1) (Ne.symm h3), upd2_apply_ne σ z (Ne.symm h2) (Ne.symm h4),
    upd2_apply_ne σ w h1 h2, upd2_apply_ne σ w h3 h4, upd2_comm σ z w h1 h2 h3 h4]
  ring

end Comm

/-! ## The `ℓ²` form as a bilinear map -/

/-- `inner` as a bilinear form. -/
noncomputable def innerB (L : ℕ) : St L →ₗ[ℝ] St L →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ inner
    (fun a b c => by simp only [inner, Pi.add_apply, add_mul, Finset.sum_add_distrib])
    (fun r a b => by simp only [inner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc])
    (fun a b c => by simp only [inner, Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun r a b => by
      simp only [inner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring)

lemma innerB_apply {L : ℕ} (x y : St L) : innerB L x y = inner x y := rfl

/-! ## The periodic chain -/

variable {N : ℕ} [NeZero N]

/-- Bond `j` of the ring: `P₂` on sites `j, j+1 (mod N)`. -/
noncomputable def rbond (j : Fin N) : St N →ₗ[ℝ] St N := bondL j (j + 1)

lemma rbond_apply (j : Fin N) (ψ : St N) : rbond j ψ = bond j (j + 1) ψ := rfl

/-- The periodic AKLT Hamiltonian `H = Σ_{j ∈ ℤ_N} P₂(j, j+1)`. -/
noncomputable def Hring (N : ℕ) [NeZero N] : St N →ₗ[ℝ] St N := ∑ j, rbond j

lemma Hring_apply (ψ : St N) : Hring N ψ = ∑ j, bond j (j + 1) ψ := by
  simp [Hring, LinearMap.sum_apply, rbond_apply]

lemma natc_ne_zero (k : ℕ) (h0 : 0 < k) (hk : k < N) : ((k : ℕ) : Fin N) ≠ 0 := by
  intro h; have := congrArg Fin.val h
  simp only [Fin.val_natCast, Nat.mod_eq_of_lt hk, Fin.val_zero] at this; omega

section Facts
variable (hN : 5 ≤ N)
include hN

lemma one_ne : (1 : Fin N) ≠ 0 := by
  simpa using natc_ne_zero (N := N) 1 (by norm_num) (by omega)
lemma two_ne : (2 : Fin N) ≠ 0 := by
  simpa using natc_ne_zero (N := N) 2 (by norm_num) (by omega)
lemma three_ne : (3 : Fin N) ≠ 0 := by
  simpa using natc_ne_zero (N := N) 3 (by norm_num) (by omega)
lemma four_ne : (4 : Fin N) ≠ 0 := by
  simpa using natc_ne_zero (N := N) 4 (by norm_num) (by omega)

/-- The five offsets `0, 1, −1, 2, −2` are pairwise distinct in `ℤ_N`, `N ≥ 5`. -/
lemma offsets_ne :
    (1 : Fin N) ≠ 0 ∧ (-1 : Fin N) ≠ 0 ∧ (2 : Fin N) ≠ 0 ∧ (-2 : Fin N) ≠ 0 ∧
    (1 : Fin N) ≠ -1 ∧ (1 : Fin N) ≠ 2 ∧ (1 : Fin N) ≠ -2 ∧ (-1 : Fin N) ≠ 2 ∧
    (-1 : Fin N) ≠ -2 ∧ (2 : Fin N) ≠ -2 := by
  have h1 := one_ne hN; have h2 := two_ne hN; have h3 := three_ne hN; have h4 := four_ne hN
  refine ⟨h1, ?_, h2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h
  · exact h1 (by linear_combination -h)
  · exact h2 (by linear_combination -h)
  · exact h2 (by linear_combination h)
  · exact h1 (by linear_combination -h)
  · exact h3 (by linear_combination h)
  · exact h3 (by linear_combination -h)
  · exact h1 (by linear_combination h)
  · exact h4 (by linear_combination h)

end Facts

/-- Offsets of the three bonds of a block. -/
def off : Fin 3 → Fin N := ![0, 1, 2]

/-- Number of pairs of offsets `(a, b)` with `off b − off a = δ`. -/
noncomputable def W (δ : Fin N) : ℝ := ∑ a : Fin 3, ∑ b : Fin 3, if δ = off b - off a then 1 else 0

lemma W_eq (δ : Fin N) : W δ = 3 * (if δ = 0 then 1 else 0) + 2 * (if δ = 1 then 1 else 0) +
    2 * (if δ = -1 then 1 else 0) + (if δ = 2 then 1 else 0) + (if δ = -2 then 1 else 0) := by
  have e1 : (2 : Fin N) - 1 = 1 := by ring
  have e2 : (1 : Fin N) - 2 = -1 := by ring
  have e3 : (0 : Fin N) - 1 = -1 := by ring
  have e4 : (0 : Fin N) - 2 = -2 := by ring
  simp only [W, off, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, sub_self, sub_zero, e1, e2, e3, e4]
  ring

/-- Translation reindexing of a block double sum. -/
lemma block_sum (f : Fin N → Fin N → ℝ) (u v : Fin N) :
    ∑ i, f (i + u) (i + v) = ∑ j, ∑ k, (if k - j = v - u then (1 : ℝ) else 0) * f j k := by
  have h : ∀ j, ∑ k, (if k - j = v - u then (1 : ℝ) else 0) * f j k = f j (j + (v - u)) := by
    intro j
    simp only [sub_eq_iff_eq_add', ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
  simp only [h]
  exact Fintype.sum_equiv (Equiv.addRight u) _ _ (fun i => by
    simp only [Equiv.coe_addRight]; congr 1; abel)

omit [NeZero N] in
/-- Exchange of a fourfold sum. -/
lemma sum_exch4 (X : Fin 3 → Fin 3 → Fin N → Fin N → ℝ) :
    ∑ a, ∑ b, ∑ j, ∑ k, X a b j k = ∑ j, ∑ k, ∑ a, ∑ b, X a b j k := by
  calc _ = ∑ a, ∑ j, ∑ b, ∑ k, X a b j k := Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ j, ∑ k, ∑ b, X a b j k :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ j, ∑ a, ∑ k, ∑ b, X a b j k := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun j _ => Finset.sum_comm

/-- **Uniform gap of the periodic AKLT chain**: `H² ≥ (1/10) H` for every `N ≥ 5`. -/
theorem ring_gap (hN : 5 ≤ N) (ψ : St N) :
    (1 / 10 : ℝ) * inner ψ (Hring N ψ) ≤ inner (Hring N ψ) (Hring N ψ) := by
  obtain ⟨o1, om1, o2, om2, o1m1, o12, o1m2, om12, om1m2, o2m2⟩ := offsets_ne hN
  have key := knabe (innerB N) (fun x => inner_self_nonneg x) (fun j : Fin N => rbond j)
    (fun j x y => bond_symm (k := j) (k' := j + 1)
      (fun h => o1 (by linear_combination -h)) x y)
    (fun j x => bond_idem (k := j) (k' := j + 1) (fun h => o1 (by linear_combination -h)) x)
    (fun j k => k - j = 1 ∨ k - j = -1)
    (by
      intro j k hjk ha x
      simp only [not_or] at ha
      have hne : k - j ≠ 0 := fun h => hjk (by linear_combination -h)
      exact bond_comm (fun h => hne (by rw [h]; ring))
        (fun h => ha.2 (by rw [h]; ring)) (fun h => ha.1 (by rw [← h]; ring))
        (fun h => hne (by linear_combination -h)) x)
    (fun i a => i + off a) (fun j k => W (k - j)) 3 2 (2 / 5)
    (by
      intro f
      rw [Finset.sum_comm]
      refine (Finset.sum_congr rfl fun a _ => Finset.sum_comm).trans ?_
      simp only [block_sum f]
      rw [sum_exch4]
      simp only [W, Finset.sum_mul])
    (by
      intro g
      rw [Finset.sum_comm]
      have h : ∀ a, ∑ i, g (i + off a) = ∑ j, g j := fun a =>
        Fintype.sum_equiv (Equiv.addRight (off a)) _ _ (fun i => rfl)
      simp only [h]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num)
    (by
      intro j; rw [sub_self, W_eq]
      simp [o1.symm, om1.symm, o2.symm, om2.symm])
    (by
      intro j k _ ha
      rcases ha with h | h <;> rw [h, W_eq]
      · simp [o1, o1m1, o12, o1m2]
      · simp [om1, o1m1.symm, om12, om1m2])
    (by
      intro j k hjk
      have hne : k - j ≠ 0 := fun h => hjk (by linear_combination -h)
      rw [W_eq]
      by_cases h1 : k - j = 1
      · simp [h1, o1, o1m1, o12, o1m2]
      by_cases h2 : k - j = -1
      · simp [h2, om1, o1m1.symm, om12, om1m2]
      by_cases h3 : k - j = 2
      · simp [h3, o2, o12.symm, om12.symm, o2m2]
      by_cases h4 : k - j = -2
      · simp [h4, om2, o1m2.symm, om1m2.symm, o2m2.symm]
      simp [hne, h1, h2, h3, h4])
    (by
      intro i x
      have e : ∑ a : Fin 3, rbond (i + off a) x =
          bond i (i + 1) x + bond (i + 1) (i + 2) x + bond (i + 2) (i + 3) x := by
        have e1 : i + 1 + 1 = i + 2 := by ring
        have e2 : i + 2 + 1 = i + 3 := by ring
        simp only [Fin.sum_univ_three, off, rbond_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, add_zero, e1, e2]
      rw [innerB_apply, innerB_apply, e]
      have hd : Distinct4 i (i + 1) (i + 2) (i + 3) :=
        ⟨fun h => o1 (by linear_combination -h), fun h => o2 (by linear_combination -h),
          fun h => three_ne hN (by linear_combination -h), fun h => o1 (by linear_combination -h),
          fun h => o2 (by linear_combination -h), fun h => o1 (by linear_combination -h)⟩
      exact local_gap hd x)
    ψ
  have e : (∑ j : Fin N, rbond j ψ) = Hring N ψ := by simp [Hring, LinearMap.sum_apply]
  rw [e, innerB_apply, innerB_apply] at key
  linarith

/-- `⟨ψ, Hψ⟩ ≥ 0` on the ring. -/
theorem ring_energy_nonneg (hN : 5 ≤ N) (ψ : St N) : 0 ≤ inner ψ (Hring N ψ) := by
  have o1 := one_ne hN
  rw [Hring_apply, inner_sum]
  exact Finset.sum_nonneg fun j _ => by
    rw [inner_bond (fun h => o1 (by linear_combination -h))]; exact inner_self_nonneg _

/-- **Spectral gap, eigenvalue form**: every eigenvalue `E` of the periodic AKLT Hamiltonian on
`N ≥ 5` sites is either `0` or at least `1/10`. -/
theorem ring_spectrum (hN : 5 ≤ N) (ψ : St N) (hψ : ψ ≠ 0) (E : ℝ) (hE : Hring N ψ = E • ψ) :
    E = 0 ∨ 1 / 10 ≤ E := by
  have hg := ring_gap hN ψ
  have hn := ring_energy_nonneg hN ψ
  have hpos : 0 < inner ψ ψ := by
    rcases (inner_self_nonneg ψ).lt_or_eq with h | h
    · exact h
    · exfalso; apply hψ; funext σ
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun σ _ => mul_self_nonneg (ψ σ))).1 h.symm σ
        (Finset.mem_univ _)
      simpa using this
  have e1 : inner ψ (E • ψ) = E * inner ψ ψ := by
    simp only [inner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have e2 : inner (E • ψ) (E • ψ) = E * E * inner ψ ψ := by
    simp only [inner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hE, e1, e2] at hg; rw [hE, e1] at hn
  have hE0 : 0 ≤ E := nonneg_of_mul_nonneg_left (by linarith) hpos
  have h' : E * (1 / 10) ≤ E * E := by nlinarith
  rcases hE0.lt_or_eq with h | h
  · right; exact le_of_mul_le_mul_left h' h
  · left; exact h.symm


/-! ## The periodic valence-bond ground state -/

section Ground

/-- `amp` of a configuration on `m + 2` sites, split as `A_{σ₀} · (middle) · A_{σ_{m+1}}`. -/
lemma amp_ends {m : ℕ} (τ : Cfg (m + 2)) :
    amp τ = Ar (τ 0) * (List.ofFn fun i : Fin m => Ar (τ i.castSucc.succ)).prod *
      Ar (τ (Fin.last (m + 1))) := by
  rw [amp, List.ofFn_succ, List.prod_cons,
    List.ofFn_succ' (fun i : Fin (m + 1) => Ar (τ i.succ)), List.concat_eq_append,
    List.prod_append, List.prod_singleton, Fin.succ_last, Matrix.mul_assoc]

/-- The wrap-around bond `(m+1, 0)` kills the periodic valence-bond state `σ ↦ tr(A_{σ₀}⋯)`. -/
lemma bond_wrap {m : ℕ} : bond (Fin.last (m + 1)) 0 (mps (m + 2) 1) = 0 := by
  funext σ
  set Mid := (List.ofFn fun i : Fin m => Ar (σ i.castSucc.succ)).prod
  have hne : (Fin.last (m + 1) : Fin (m + 2)) ≠ 0 := by simp [Fin.ext_iff]
  have hsplit : ∀ z, amp (upd2 σ (Fin.last (m + 1)) 0 z) = Ar z.2 * Mid * Ar z.1 := by
    intro z
    have hm : (List.ofFn fun i : Fin m => Ar (upd2 σ (Fin.last (m + 1)) 0 z i.castSucc.succ)) =
        List.ofFn fun i : Fin m => Ar (σ i.castSucc.succ) := by
      congr 1; funext i
      rw [upd2_apply_ne σ z (by simp [Fin.ext_iff]; omega) (Fin.succ_ne_zero _)]
    rw [amp_ends, upd2_k hne, upd2_k', hm]
  simp only [bond, mps, LinearMap.coe_mk, AddHom.coe_mk, hsplit, Pi.zero_apply, Matrix.one_mul]
  calc ∑ z, P (σ (Fin.last (m + 1)), σ 0) z * Matrix.trace (Ar z.2 * Mid * Ar z.1)
      = Matrix.trace ((∑ z, P (σ (Fin.last (m + 1)), σ 0) z • (Ar z.1 * Ar z.2)) * Mid) := by
        simp only [Finset.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul,
          smul_eq_mul]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
    _ = 0 := by rw [local_kernel]; simp

/-- The periodic valence-bond state `Ω(σ) = tr(A_{σ₀} ⋯ A_{σ_{N−1}})` is annihilated by every
bond projector of the ring, it is nonzero, hence `Hring N Ω = 0`: `0` is an eigenvalue. -/
theorem ring_ground (hN : 5 ≤ N) :
    mps N 1 ≠ 0 ∧ (∀ j : Fin N, bond j (j + 1) (mps N 1) = 0) ∧ Hring N (mps N 1) = 0 := by
  have hb : ∀ j : Fin N, bond j (j + 1) (mps N 1) = 0 := by
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
    intro j
    by_cases hj : j = Fin.last (m + 1)
    · subst hj
      have : (Fin.last (m + 1) : Fin (m + 2)) + 1 = 0 := Fin.last_add_one _
      rw [this]; exact bond_wrap
    · have hlt : j.val < m + 1 := by
        have := Fin.val_lt_last hj; simpa using this
      have := bond_mps (L := m + 2) ⟨j.val, by omega⟩ 1
      have e1 : site (L := m + 2) ⟨j.val, by omega⟩ = j := Fin.ext rfl
      have e2 : site' (L := m + 2) ⟨j.val, by omega⟩ = j + 1 := by
        apply Fin.ext
        rw [Fin.val_add_one_of_lt (Fin.lt_last_iff_ne_last.2 hj)]; rfl
      rwa [e1, e2] at this
  refine ⟨?_, hb, ?_⟩
  · intro h
    have := mps_injective (L := N) (by omega) (h.trans (map_zero (mps N)).symm)
    exact one_ne_zero this
  · rw [Hring_apply]; exact Finset.sum_eq_zero fun j _ => hb j

end Ground

end APEX.AKLT.Gap

