import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.List.OfFn
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# The spin-1 AKLT chain: valence-bond (MPS) ground states for every length

Spin-1 one-site basis `e₀ = |+1⟩, e₁ = |0⟩, e₂ = |−1⟩`; `Sz = diag(1,0,−1)`,
`S₊ = √2 T₊`, `S₋ = √2 T₋` with the integer matrices `T₊ = e₀e₁ᵀ + e₁e₂ᵀ`, `T₋ = T₊ᵀ`.
Two sites: `SS = S₁·S₂ = Sz⊗Sz + T₊⊗T₋ + T₋⊗T₊` (`= Sz⊗Sz + ½(S₊⊗S₋ + S₋⊗S₊)`), and the
AKLT bond projector onto total spin 2, `P₂ = 1/3 + SS/2 + SS²/6`, i.e. `6P₂ = M6 = 2 + 3SS + SS²`.

## Proved (no `sorry`, no `native_decide`; small integer checks by `decide +kernel`)
* One site: `[T₊,T₋] = Sz` (i.e. `[S₊,S₋] = 2Sz`), Casimir `Sz² + T₊T₋ + T₋T₊ = 2` (`S² = 2`).
* Bond: `SS` has minimal-polynomial relation `(SS−1)(SS+1)(SS+2) = 0` (total spin 2, 1, 0);
  `M6² = 6·M6`, `M6ᵀ = M6`, `SS·M6 = M6`, `tr M6 = 30`: `P₂` is the orthogonal projector onto
  the `SS = 1` (spin-2) eigenspace, of rank 5.
* MPS: with the (gauge-transformed, integer) AKLT tensors `A₊ = [[0,1],[0,0]]`, `A₀ = [[−1,0],[0,1]]`,
  `A₋ = [[0,0],[−2,0]]` (`= D A^{std} D⁻¹`, `D = diag(1,√2)`, of the usual
  `√2σ₊, −σ_z, −√2σ₋`), the **local annihilation identity** `Σ_{c,d} P₂[(a,b),(c,d)] A_c A_d = 0`
  (`local_kernel`).
* Chain of any length `L` (`ℝ`-valued wave functions on `Fin L → Fin 3`), bond operators
  `bond k k'` (`P₂` on sites `k,k'`, identity elsewhere), `H = Σ_{k<L−1} bond k (k+1)`:
  - `bond_symm`, `bond_idem`: each bond operator is a symmetric idempotent (orthogonal projector);
  - `energy_eq`: `⟨ψ, Hψ⟩ = Σ_k ‖bond_k ψ‖²`, hence `energy_nonneg : ⟨ψ,Hψ⟩ ≥ 0`;
  - `H_eq_zero_iff`: `Hψ = 0 ↔ ∀ k, bond_k ψ = 0` (frustration-freeness);
  - `bond_mps`: for every boundary matrix `B`, the valence-bond state
    `ψ_B(σ) = tr(B A_{σ₀} ⋯ A_{σ_{L−1}})` is annihilated by every bond projector, so `Hψ_B = 0`:
    the AKLT states are exact zero-energy **ground states** for every `L`;
  - `mps_injective`, `four_le_finrank_ground`: for `L ≥ 2`, `B ↦ ψ_B` is injective, so the
    zero-energy (ground) space has dimension at least 4.
NOT proved: that the ground space has dimension *exactly* 4 (upper bound), the spectral gap.
-/

namespace APEX.AKLT.Chain

open Matrix BigOperators

/-! ## One site and one bond (integer matrices) -/

def Sz : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; 0, 0, 0; 0, 0, -1]
/-- `S₊ = √2 T₊`. -/
def Tp : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, 0; 0, 0, 1; 0, 0, 0]
/-- `S₋ = √2 T₋`. -/
def Tm : Matrix (Fin 3) (Fin 3) ℤ := !![0, 0, 0; 1, 0, 0; 0, 1, 0]

theorem Tm_eq : Tm = Tpᵀ := by decide +kernel
/-- `[S₊,S₋] = 2 S_z`. -/
theorem comm_Tp_Tm : Tp * Tm - Tm * Tp = Sz := by decide +kernel
/-- `S² = S_z² + ½(S₊S₋ + S₋S₊) = 2 = s(s+1)`. -/
theorem casimir : Sz * Sz + Tp * Tm + Tm * Tp = 2 := by decide +kernel

/-- `S₁·S₂`. -/
def SS : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℤ :=
  kroneckerMap (· * ·) Sz Sz + kroneckerMap (· * ·) Tp Tm + kroneckerMap (· * ·) Tm Tp

/-- `M6 = 6 P₂ = 2 + 3 SS + SS²`. -/
def M6 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℤ := 2 + 3 • SS + SS * SS

theorem SS_minpoly : (SS - 1) * (SS + 1) * (SS + 2) = 0 := by decide +kernel
theorem M6_sq : M6 * M6 = 6 • M6 := by decide +kernel
theorem M6_symm : M6ᵀ = M6 := by decide +kernel
theorem SS_M6 : SS * M6 = M6 := by decide +kernel
theorem trace_M6 : trace M6 = 30 := by decide +kernel

/-- AKLT tensors (integer gauge). -/
def A : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ := ![!![0, 1; 0, 0], !![-1, 0; 0, 1], !![0, 0; -2, 0]]

/-- Local annihilation: `Σ_{c,d} (6P₂)[(a,b),(c,d)] A_c A_d = 0`. -/
theorem local_kernel_int (a b : Fin 3) :
    ∑ c : Fin 3, ∑ d : Fin 3, M6 (a, b) (c, d) • (A c * A d) = 0 := by
  revert a b; decide +kernel

/-! ## Real form -/

/-- `P₂` with real entries. -/
noncomputable def P (x y : Fin 3 × Fin 3) : ℝ := (M6 x y : ℝ) / 6

lemma P_symm (x y : Fin 3 × Fin 3) : P x y = P y x := by
  have h := congrFun (congrFun M6_symm y) x
  simp only [Matrix.transpose_apply] at h
  simp only [P, h]

lemma P_sq (x y : Fin 3 × Fin 3) : ∑ z, P x z * P z y = P x y := by
  have h := congrFun (congrFun M6_sq x) y
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at h
  have h' : (∑ z, (M6 x z : ℝ) * M6 z y) = 6 * M6 x y := by exact_mod_cast h
  simp only [P]
  rw [show (∑ z, (M6 x z : ℝ) / 6 * ((M6 z y : ℝ) / 6)) = (∑ z, (M6 x z : ℝ) * M6 z y) / 36 by
    rw [eq_div_iff (by norm_num), Finset.sum_mul]; exact Finset.sum_congr rfl fun z _ => by ring, h']
  ring

/-- AKLT tensors as real matrices. -/
noncomputable def Ar (c : Fin 3) : Matrix (Fin 2) (Fin 2) ℝ := (A c).map (Int.cast : ℤ → ℝ)

/-- Local annihilation identity over `ℝ`: `Σ_z P₂[x,z] A_{z₁} A_{z₂} = 0`. -/
theorem local_kernel (x : Fin 3 × Fin 3) : ∑ z, P x z • (Ar z.1 * Ar z.2) = 0 := by
  have h := local_kernel_int x.1 x.2
  ext i j
  have hij := congrFun (congrFun h i) j
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
    smul_eq_mul, Matrix.zero_apply] at hij ⊢
  simp only [P, Ar, Matrix.map_apply, Fintype.sum_prod_type]
  have hij' : ∑ c, ∑ d, ((M6 (x.1, x.2) (c, d) : ℝ) * ((A c i 0 : ℝ) * A d 0 j
      + (A c i 1 : ℝ) * A d 1 j)) = 0 := by exact_mod_cast hij
  rw [show x = (x.1, x.2) from rfl]
  rw [← mul_eq_zero_of_right (1 / 6 : ℝ) hij', Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ => by ring

/-! ## The chain -/

variable {L : ℕ}

/-- Spin configurations of a chain of length `L`. -/
abbrev Cfg (L : ℕ) := Fin L → Fin 3
/-- Real wave functions. -/
abbrev St (L : ℕ) := Cfg L → ℝ

/-- Overwrite sites `k, k'` by the pair `z`. -/
def upd2 (σ : Cfg L) (k k' : Fin L) (z : Fin 3 × Fin 3) : Cfg L :=
  Function.update (Function.update σ k z.1) k' z.2

section upd
variable {k k' : Fin L} (hk : k ≠ k') (σ : Cfg L) (z w : Fin 3 × Fin 3)
include hk

lemma upd2_k : upd2 σ k k' z k = z.1 := by simp [upd2, Function.update_apply, hk]
omit hk in
lemma upd2_k' : upd2 σ k k' z k' = z.2 := by simp [upd2]
omit hk in
lemma upd2_upd2 : upd2 (upd2 σ k k' z) k k' w = upd2 σ k k' w := by
  funext j; simp only [upd2, Function.update_apply]; split_ifs <;> rfl
lemma upd2_self : upd2 σ k k' (σ k, σ k') = σ := by
  funext j; simp only [upd2, Function.update_apply]; split_ifs with h1 h2 <;> subst_vars <;> rfl
lemma upd2_back : upd2 (upd2 σ k k' z) k k' (σ k, σ k') = σ := by
  rw [upd2_upd2, upd2_self hk]
end upd

/-- The bond operator `P₂` on sites `k, k'` (identity elsewhere). -/
noncomputable def bond (k k' : Fin L) (ψ : St L) : St L :=
  fun σ => ∑ z, P (σ k, σ k') z * ψ (upd2 σ k k' z)

/-- `ℓ²` inner product of wave functions. -/
def inner (φ ψ : St L) : ℝ := ∑ σ, φ σ * ψ σ

/-- The involution `(σ, z) ↦ (σ[k,k' ↦ z], (σ k, σ k'))`. -/
def swapE (k k' : Fin L) (hk : k ≠ k') : Equiv (Cfg L × (Fin 3 × Fin 3)) (Cfg L × (Fin 3 × Fin 3)) where
  toFun x := (upd2 x.1 k k' x.2, (x.1 k, x.1 k'))
  invFun x := (upd2 x.1 k k' x.2, (x.1 k, x.1 k'))
  left_inv x := by
    obtain ⟨σ, z⟩ := x
    simp only [upd2_k hk, upd2_k', upd2_back hk]
  right_inv x := by
    obtain ⟨σ, z⟩ := x
    simp only [upd2_k hk, upd2_k', upd2_back hk]

/-- Each bond operator is symmetric. -/
theorem bond_symm {k k' : Fin L} (hk : k ≠ k') (φ ψ : St L) :
    inner φ (bond k k' ψ) = inner (bond k k' φ) ψ := by
  have e := (swapE k k' hk).sum_comp
    (fun x => φ x.1 * (P (x.1 k, x.1 k') x.2 * ψ (upd2 x.1 k k' x.2)))
  have L1 : inner φ (bond k k' ψ) =
      ∑ x : Cfg L × (Fin 3 × Fin 3), φ x.1 * (P (x.1 k, x.1 k') x.2 * ψ (upd2 x.1 k k' x.2)) := by
    simp only [inner, bond, Finset.mul_sum, Fintype.sum_prod_type]
  rw [L1, ← e]
  simp only [inner, bond, Finset.sum_mul, Fintype.sum_prod_type, swapE, Equiv.coe_fn_mk,
    upd2_k hk, upd2_k', upd2_back hk]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => ?_
  rw [P_symm]; ring

/-- Each bond operator is idempotent. -/
theorem bond_idem {k k' : Fin L} (hk : k ≠ k') (ψ : St L) : bond k k' (bond k k' ψ) = bond k k' ψ := by
  funext σ
  simp only [bond, upd2_k hk, upd2_k', upd2_upd2, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← P_sq, Finset.sum_mul]
  exact Finset.sum_congr rfl fun z _ => by ring

/-- `⟨ψ, P ψ⟩ = ‖P ψ‖²`. -/
theorem inner_bond {k k' : Fin L} (hk : k ≠ k') (ψ : St L) :
    inner ψ (bond k k' ψ) = inner (bond k k' ψ) (bond k k' ψ) := by
  conv_lhs => rw [← bond_idem hk ψ]
  rw [bond_symm hk]

lemma inner_self_nonneg (φ : St L) : 0 ≤ inner φ φ :=
  Finset.sum_nonneg fun σ _ => mul_self_nonneg (φ σ)

/-- The bond operator as a linear map. -/
noncomputable def bondL (k k' : Fin L) : St L →ₗ[ℝ] St L where
  toFun := bond k k'
  map_add' φ ψ := by
    funext σ; simp only [bond, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a ψ := by
    funext σ; simp only [bond, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by ring

/-- Sites `k, k+1` for `k < L − 1`. -/
def site (k : Fin (L - 1)) : Fin L := ⟨k.val, by have := k.isLt; omega⟩
def site' (k : Fin (L - 1)) : Fin L := ⟨k.val + 1, by have := k.isLt; omega⟩

lemma site_ne (k : Fin (L - 1)) : site k ≠ site' k := by
  simp [site, site', Fin.ext_iff]

/-- The AKLT Hamiltonian of the open chain, `H = Σ_{k<L−1} P₂(k, k+1)`. -/
noncomputable def H (L : ℕ) : St L →ₗ[ℝ] St L := ∑ k : Fin (L - 1), bondL (site k) (site' k)

lemma H_apply (ψ : St L) : H L ψ = ∑ k : Fin (L - 1), bond (site k) (site' k) ψ := by
  simp [H, bondL]

lemma inner_sum (φ : St L) {ι : Type*} (s : Finset ι) (f : ι → St L) :
    inner φ (∑ i ∈ s, f i) = ∑ i ∈ s, inner φ (f i) := by
  simp only [inner, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

/-- `⟨ψ, Hψ⟩ = Σ_k ‖P₂(k,k+1) ψ‖²`. -/
theorem energy_eq (ψ : St L) :
    inner ψ (H L ψ) = ∑ k : Fin (L - 1), inner (bond (site k) (site' k) ψ) (bond (site k) (site' k) ψ) := by
  rw [H_apply, inner_sum]
  exact Finset.sum_congr rfl fun k _ => inner_bond (site_ne k) ψ

/-- `H ⪰ 0`. -/
theorem energy_nonneg (ψ : St L) : 0 ≤ inner ψ (H L ψ) := by
  rw [energy_eq]; exact Finset.sum_nonneg fun k _ => inner_self_nonneg _

/-- Frustration-freeness: `Hψ = 0` iff every bond projector kills `ψ`. -/
theorem H_eq_zero_iff (ψ : St L) :
    H L ψ = 0 ↔ ∀ k : Fin (L - 1), bond (site k) (site' k) ψ = 0 := by
  constructor
  · intro h k
    have h0 : inner ψ (H L ψ) = 0 := by rw [h]; simp [inner]
    rw [energy_eq] at h0
    have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => inner_self_nonneg _)).1 h0 k
      (Finset.mem_univ _)
    funext σ
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun σ _ => mul_self_nonneg _)).1 hk σ
      (Finset.mem_univ _)
    simpa using this
  · intro h
    rw [H_apply]; exact Finset.sum_eq_zero fun k _ => h k

/-! ## Valence-bond (MPS) states -/

/-- `A_{σ₀} A_{σ₁} ⋯ A_{σ_{L−1}}`. -/
noncomputable def amp (σ : Cfg L) : Matrix (Fin 2) (Fin 2) ℝ := (List.ofFn fun j => Ar (σ j)).prod

/-- The valence-bond state with boundary matrix `B`: `ψ_B(σ) = tr(B A_{σ₀} ⋯ A_{σ_{L−1}})`. -/
noncomputable def mps (L : ℕ) : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] St L where
  toFun B := fun σ => trace (B * amp σ)
  map_add' B C := by funext σ; simp [Matrix.add_mul, trace_add]
  map_smul' a B := by funext σ; simp [Matrix.smul_mul, trace_smul]

lemma prod_split {α : Type*} [Monoid α] (l : List α) (k : ℕ) (h : k + 1 < l.length) :
    l.prod = (l.take k).prod * l[k] * l[k + 1] * (l.drop (k + 2)).prod := by
  have e : l.drop k = l[k] :: l[k + 1] :: l.drop (k + 2) := by
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
  calc l.prod = (l.take k ++ l.drop k).prod := by rw [List.take_append_drop]
    _ = _ := by rw [e, List.prod_append, List.prod_cons, List.prod_cons]; simp only [mul_assoc]

lemma take_ofFn_congr {α : Type*} (f g : Fin L → α) (k : ℕ)
    (h : ∀ j : Fin L, j.val < k → f j = g j) : (List.ofFn f).take k = (List.ofFn g).take k := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_take, List.getElem_ofFn]
  apply h; simp at h1; simp; omega

lemma drop_ofFn_congr {α : Type*} (f g : Fin L → α) (k : ℕ)
    (h : ∀ j : Fin L, k ≤ j.val → f j = g j) : (List.ofFn f).drop k = (List.ofFn g).drop k := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_drop, List.getElem_ofFn]
  apply h; simp

/-- **AKLT ground states.**  Every bond projector annihilates every valence-bond state. -/
theorem bond_mps (k : Fin (L - 1)) (B : Matrix (Fin 2) (Fin 2) ℝ) :
    bond (site k) (site' k) (mps L B) = 0 := by
  funext σ
  have hk := k.isLt
  set T := ((List.ofFn fun j => Ar (σ j)).take k.val).prod
  set D := ((List.ofFn fun j => Ar (σ j)).drop (k.val + 2)).prod
  have hsplit : ∀ z, amp (upd2 σ (site k) (site' k) z) = T * (Ar z.1 * Ar z.2) * D := by
    intro z
    rw [amp, prod_split _ k.val (by simp; omega)]
    rw [take_ofFn_congr (fun j => Ar (upd2 σ (site k) (site' k) z j)) (fun j => Ar (σ j)) k.val
      (fun j hj => by
        simp only [upd2, Function.update_apply, site, site', Fin.ext_iff]
        rw [ite_cond_eq_false _ _ (by simp; omega), ite_cond_eq_false _ _ (by simp; omega)]),
      drop_ofFn_congr (fun j => Ar (upd2 σ (site k) (site' k) z j)) (fun j => Ar (σ j))
      (k.val + 2) (fun j hj => by
        simp only [upd2, Function.update_apply, site, site', Fin.ext_iff]
        rw [ite_cond_eq_false _ _ (by simp; omega), ite_cond_eq_false _ _ (by simp; omega)])]
    simp only [List.getElem_ofFn]
    have e1 : upd2 σ (site k) (site' k) z ⟨k.val, by omega⟩ = z.1 := upd2_k (site_ne k) σ z
    have e2 : upd2 σ (site k) (site' k) z ⟨k.val + 1, by omega⟩ = z.2 := upd2_k' σ z
    rw [e1, e2]; simp only [mul_assoc]; rfl
  simp only [bond, mps, LinearMap.coe_mk, AddHom.coe_mk, hsplit, Pi.zero_apply]
  calc ∑ z, P (σ (site k), σ (site' k)) z * trace (B * (T * (Ar z.1 * Ar z.2) * D))
      = trace (B * (T * (∑ z, P (σ (site k), σ (site' k)) z • (Ar z.1 * Ar z.2)) * D)) := by
        simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
    _ = 0 := by rw [local_kernel]; simp

/-- Hence `H ψ_B = 0`: valence-bond states are exact zero-energy ground states (`H ⪰ 0`). -/
theorem H_mps (B : Matrix (Fin 2) (Fin 2) ℝ) : H L (mps L B) = 0 :=
  (H_eq_zero_iff _).2 fun k => bond_mps k B

/-- The zero-energy (= ground) space. -/
noncomputable def ground (L : ℕ) : Submodule ℝ (St L) := LinearMap.ker (H L)

lemma Ar_one : Ar 1 = diagonal ![-1, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Ar, A]

/-- Configuration `(a, b, 0, 0, …, 0)` (site value `1` is `m = 0`). -/
def cfgAB (r : ℕ) (a b : Fin 3) : Cfg (r + 2) := fun j => if j.val = 0 then a else if j.val = 1 then b else 1

lemma amp_cfgAB (r : ℕ) (a b : Fin 3) :
    amp (cfgAB r a b) = Ar a * Ar b * diagonal ![(-1) ^ r, 1] := by
  rw [amp, List.ofFn_succ, List.ofFn_succ]
  have : (List.ofFn fun i : Fin r => Ar (cfgAB r a b i.succ.succ)) = List.replicate r (Ar 1) := by
    rw [← List.ofFn_const]; congr 1
  rw [this, List.prod_cons, List.prod_cons, List.prod_replicate, Ar_one, diagonal_pow]
  simp only [cfgAB, mul_assoc]
  have hd : (![-1, 1] : Fin 2 → ℝ) ^ r = ![(-1) ^ r, 1] := by
    funext i; fin_cases i <;> simp
  rw [hd]; simp

/-- For `L ≥ 2` the valence-bond states `ψ_B` are linearly independent in `B`. -/
theorem mps_injective (hL : 2 ≤ L) : Function.Injective (mps L) := by
  obtain ⟨r, rfl⟩ : ∃ r, L = r + 2 := ⟨L - 2, by omega⟩
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro B hB
  have h : ∀ a b, trace (B * (Ar a * Ar b * diagonal ![(-1) ^ r, 1])) = 0 := fun a b => by
    have := congrFun hB (cfgAB r a b)
    simpa [mps, amp_cfgAB] using this
  have hs : ((-1 : ℝ) ^ r) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h11 := h 1 1; have h02 := h 0 2; have h01 := h 0 1; have h21 := h 2 1
  simp [Ar, A, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at h11 h02 h01 h21
  rw [h02, zero_mul, zero_add] at h11
  ext i j; fin_cases i <;> fin_cases j <;> simp [h02, h01, h21, h11]

/-- The ground space of the open AKLT chain of length `L ≥ 2` has dimension at least `4`. -/
theorem four_le_finrank_ground (hL : 2 ≤ L) : 4 ≤ Module.finrank ℝ (ground L) := by
  let f : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] ground L :=
    LinearMap.codRestrict (ground L) (mps L) (fun B => H_mps B)
  have hf : Function.Injective f := fun B C h => mps_injective hL (congrArg Subtype.val h)
  have := LinearMap.finrank_le_finrank_of_injective hf
  simpa [Module.finrank_matrix] using this

end APEX.AKLT.Chain

