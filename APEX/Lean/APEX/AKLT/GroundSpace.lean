import APEX.AKLT.Chain

/-!
# The spin-1 AKLT chain: the open-chain ground space is exactly 4-dimensional

Builds on `APEX.AKLT.Chain` (bond projectors `bond k k'`, `H = Σ_{k<L−1} P₂(k,k+1)`, the
integer gauge-transformed tensors `A₊ = [[0,1],[0,0]]`, `A₀ = diag(−1,1)`, `A₋ = [[0,0],[−2,0]]`,
the valence-bond map `mps L : M₂(ℝ) → ℝ^{3^L}`, `B ↦ (σ ↦ tr(B A_{σ₀} ⋯ A_{σ_{L−1}}))`, and
`mps_injective`, `four_le_finrank_ground`).

## Proved (no `sorry`, no `native_decide`; one small integer table check by `decide +kernel`)
* `base_alg` (two sites): every `u ∈ ker P₂ ⊂ ℝ³⊗ℝ³` equals `u(a,b) = tr(B A_a A_b)` for an
  explicit `B` linear in `u`.
* `step_alg` (extension / intersection step, finite linear algebra in 12 unknowns): if
  `B : Fin 3 → M₂` satisfies `Σ_{c,d} P₂[(b,s),(c,d)] tr(B_d A_a A_c) = 0` for all `a,b,s`,
  then `B_d = A_d X` for a single `X ∈ M₂`.
* `mem_range_of_bonds` (induction on the length, appending one site at the right): for every
  `L ≥ 2`, any `ψ` killed by all nearest-neighbour bond projectors is a valence-bond state
  `ψ = mps L B`. In the step `L → L+1` one writes `ψ(τ,s) = tr(B_s amp(τ))` by the induction
  hypothesis, evaluates the last bond on configurations `(0,…,0,a,b,s)` (`m=0` is the site value
  `1`, `A₀² = 1`) and applies `step_alg` to `B_d A₀^{L−2}`.
* `ground_eq_range`: for `L ≥ 2`, `ker H = range (mps L)` (the joint kernel of the bond
  projectors is exactly the span of the AKLT valence-bond states).
* `finrank_ground`: **for every `L ≥ 2`, `dim ker H_L = 4`** (open chain), and
  `finrank_joint_kernel`: the same for `⨅_k ker P₂(k,k+1)`.

## NOT proved
* Any spectral gap (uniform in `L`) for `H_L`, open or periodic. Missing ingredients: either
  (Knabe) an explicit finite-size gap `Δ_n > 1/(n−1)` for some `n` (for the periodic chain the
  required local gap of an open block of `n` sites) together with a formalisation of Knabe's
  operator inequality `H² ≥ c·H`, or (Nachtergaele martingale method) a bound
  `‖G_{[1,n]} G_{[n−l,n+1]} − G_{[1,n+1]}‖ ≤ ε < 1/√l` (overlap `l`) on ground-state
  projectors, uniformly in `n`, which needs
  transfer-matrix estimates (the AKLT transfer operator has subleading eigenvalue `−1/3`).
-/

namespace APEX.AKLT.GroundSpace

open Matrix BigOperators APEX.AKLT.Chain

/-! ## Explicit table of `M6 = 6 P₂` -/

/-- `M6` as an explicit table `tab b s c d = M6 (b,s) (c,d)`. -/
def tab : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℤ :=
  ![![![![6, 0, 0], ![0, 0, 0], ![0, 0, 0]],
      ![![0, 3, 0], ![3, 0, 0], ![0, 0, 0]],
      ![![0, 0, 1], ![0, 2, 0], ![1, 0, 0]]],
    ![![![0, 3, 0], ![3, 0, 0], ![0, 0, 0]],
      ![![0, 0, 2], ![0, 4, 0], ![2, 0, 0]],
      ![![0, 0, 0], ![0, 0, 3], ![0, 3, 0]]],
    ![![![0, 0, 1], ![0, 2, 0], ![1, 0, 0]],
      ![![0, 0, 0], ![0, 0, 3], ![0, 3, 0]],
      ![![0, 0, 0], ![0, 0, 0], ![0, 0, 6]]]]

theorem M6_eq (b s c d : Fin 3) : M6 (b, s) (c, d) = tab b s c d := by
  revert b s c d; decide +kernel

lemma P_eq (b s c d : Fin 3) : P (b, s) (c, d) = (tab b s c d : ℝ) / 6 := by
  simp only [P, M6_eq]

lemma Ar0 : Ar 0 = !![0, 1; 0, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Ar, A]
lemma Ar1 : Ar 1 = !![-1, 0; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Ar, A]
lemma Ar2 : Ar 2 = !![0, 0; -2, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Ar, A]

/-! ## The two finite linear-algebra facts -/

/-- **Two-site kernel.** Every vector in `ker P₂ ⊂ ℝ³ ⊗ ℝ³` is a valence-bond state
`u(a,b) = tr(B A_a A_b)`, with an explicit boundary matrix `B` (linear in `u`). -/
theorem base_alg (u : Fin 3 → Fin 3 → ℝ)
    (h : ∀ a b : Fin 3, ∑ z : Fin 3 × Fin 3, P (a, b) z * u z.1 z.2 = 0) (a b : Fin 3) :
    u a b = trace (!![-u 0 2 / 2, u 2 1 / 2; u 0 1, u 0 2 / 2 + u 1 1] * (Ar a * Ar b)) := by
  have h00 := h 0 0; have h01 := h 0 1; have h02 := h 0 2; have h12 := h 1 2; have h22 := h 2 2
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, P_eq]
    at h00 h01 h02 h12 h22
  simp [tab] at h00 h01 h02 h12 h22
  fin_cases a <;> fin_cases b <;>
    simp [Ar0, Ar1, Ar2, Matrix.trace_fin_two] <;> linarith

/-- **Extension step.** If three boundary matrices `B_d` satisfy the bond-annihilation
condition `Σ_{c,d} P₂[(b,s),(c,d)] tr(B_d A_a A_c) = 0` for all `a, b, s`, then
`B_d = A_d X` for one matrix `X` (explicitly, `X` is read off from `B_1 = A₀ X`). -/
theorem step_alg (B : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ)
    (h : ∀ a b s : Fin 3, ∑ z : Fin 3 × Fin 3, P (b, s) z * trace (B z.2 * (Ar a * Ar z.1)) = 0)
    (d : Fin 3) : B d = Ar d * !![-B 1 0 0, -B 1 0 1; B 1 1 0, B 1 1 1] := by
  have h002 := h 0 0 2; have h001 := h 0 0 1; have h012 := h 0 1 2; have h102 := h 1 0 2
  have h101 := h 1 0 1; have h022 := h 0 2 2; have h122 := h 1 2 2; have h112 := h 1 1 2
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three, P_eq]
    at h002 h001 h012 h102 h101 h022 h122 h112
  simp [tab, Matrix.vecHead, Matrix.vecTail, Ar0, Ar1, Ar2, Matrix.trace_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two]
    at h002 h001 h012 h102 h101 h022 h122 h112
  fin_cases d <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Ar0, Ar1, Ar2, Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

/-! ## Chains: appending a site -/

variable {L : ℕ}

/-- Append a last site. -/
def sn (τ : Cfg L) (s : Fin 3) : Cfg (L + 1) := Fin.snoc τ s

lemma sn_init (σ : Cfg (L + 1)) : sn (Fin.init σ) (σ (Fin.last L)) = σ := Fin.snoc_init_self σ

lemma sn_castSucc (τ : Cfg L) (s : Fin 3) (i : Fin L) : sn τ s i.castSucc = τ i :=
  Fin.snoc_castSucc (α := fun _ => Fin 3) _ _ _

lemma sn_last (τ : Cfg L) (s : Fin 3) : sn τ s (Fin.last L) = s :=
  Fin.snoc_last (α := fun _ => Fin 3) _ _

lemma amp_sn (τ : Cfg L) (s : Fin 3) : amp (sn τ s) = amp τ * Ar s := by
  rw [amp, List.ofFn_succ', List.prod_concat, sn_last]
  simp only [sn_castSucc]; rfl

lemma amp_zero (τ : Cfg 0) : amp τ = 1 := by simp [amp]

lemma amp_ones (m : ℕ) : amp (fun _ : Fin m => (1 : Fin 3)) = Ar 1 ^ m := by
  simp [amp, List.ofFn_const, List.prod_replicate]

lemma Ar_one_sq : Ar 1 * Ar 1 = 1 := by
  rw [Ar_one, diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; fin_cases i <;> simp

lemma Ar_one_pow_sq (m : ℕ) : Ar 1 ^ m * Ar 1 ^ m = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, sq, Ar_one_sq, one_pow]

lemma upd2_sn (τ : Cfg L) (s : Fin 3) (i j : Fin L) (z : Fin 3 × Fin 3) :
    upd2 (sn τ s) i.castSucc j.castSucc z = sn (upd2 τ i j z) s := by
  simp only [upd2, sn, Fin.snoc_update]

/-- A bond of the `L`-chain, seen as a bond of the `(L+1)`-chain. -/
def liftK (k : Fin (L - 1)) : Fin (L + 1 - 1) := ⟨k.val, by have := k.isLt; omega⟩

lemma site_liftK (k : Fin (L - 1)) : site (liftK k) = (site k).castSucc := Fin.ext rfl
lemma site'_liftK (k : Fin (L - 1)) : site' (liftK k) = (site' k).castSucc := Fin.ext rfl

/-- Inner bonds commute with fixing the last spin. -/
lemma bond_sn (ψ : St (L + 1)) (k : Fin (L - 1)) (τ : Cfg L) (s : Fin 3) :
    bond (site (liftK k)) (site' (liftK k)) ψ (sn τ s)
      = bond (site k) (site' k) (fun τ => ψ (sn τ s)) τ := by
  rw [site_liftK, site'_liftK]
  simp only [bond, upd2_sn, sn_castSucc]

/-- The last bond of the `(L+2)`-chain. -/
def lastK (L : ℕ) : Fin (L + 2 - 1) := ⟨L, by omega⟩

lemma site_lastK : site (lastK L) = (Fin.last L).castSucc := Fin.ext rfl
lemma site'_lastK : site' (lastK L) = Fin.last (L + 1) := Fin.ext rfl

lemma bond_last (ψ : St (L + 2)) (R : Cfg L) (b s : Fin 3) :
    bond (site (lastK L)) (site' (lastK L)) ψ (sn (sn R b) s)
      = ∑ z : Fin 3 × Fin 3, P (b, s) z * ψ (sn (sn R z.1) z.2) := by
  rw [site_lastK, site'_lastK]
  simp only [bond, upd2, sn, ← Fin.snoc_update, Fin.update_snoc_last, Fin.snoc_castSucc,
    Fin.snoc_last]

/-! ## The ground space is spanned by the valence-bond states -/

/-- Base case `L = 2`. -/
theorem base (ψ : St 2) (h : ∀ k : Fin (2 - 1), bond (site k) (site' k) ψ = 0) :
    ∃ B, mps 2 B = ψ := by
  let R : Cfg 0 := Fin.elim0
  let u : Fin 3 → Fin 3 → ℝ := fun a b => ψ (sn (sn R a) b)
  have hu : ∀ a b : Fin 3, ∑ z : Fin 3 × Fin 3, P (a, b) z * u z.1 z.2 = 0 := fun a b => by
    have := congrFun (h (lastK 0)) (sn (sn R a) b)
    rw [bond_last, Pi.zero_apply] at this; exact this
  refine ⟨!![-u 0 2 / 2, u 2 1 / 2; u 0 1, u 0 2 / 2 + u 1 1], funext fun σ => ?_⟩
  rw [← sn_init σ, ← sn_init (Fin.init σ)]
  have hR : Fin.init (Fin.init σ) = R := funext fun x => x.elim0
  rw [hR]
  simp only [mps, LinearMap.coe_mk, AddHom.coe_mk, amp_sn, amp_zero, one_mul]
  exact (base_alg u hu _ _).symm

/-- Extension step `L + 2 → L + 3`. -/
theorem step (m : ℕ)
    (ih : ∀ ψ : St (m + 2), (∀ k : Fin (m + 2 - 1), bond (site k) (site' k) ψ = 0) →
      ∃ B, mps (m + 2) B = ψ)
    (ψ : St (m + 2 + 1)) (h : ∀ k : Fin (m + 2 + 1 - 1), bond (site k) (site' k) ψ = 0) :
    ∃ B, mps (m + 2 + 1) B = ψ := by
  have hφ : ∀ s : Fin 3, ∀ k : Fin (m + 2 - 1),
      bond (site k) (site' k) (fun τ => ψ (sn τ s)) = 0 := fun s k => funext fun τ => by
    rw [← bond_sn]; exact congrFun (h (liftK k)) _
  choose B hB using fun s => ih _ (hφ s)
  let D : Matrix (Fin 2) (Fin 2) ℝ := Ar 1 ^ m
  let R : Fin 3 → Cfg (m + 1) := fun a => sn (fun _ => 1) a
  have key : ∀ a b s : Fin 3, ∑ z : Fin 3 × Fin 3,
      P (b, s) z * trace ((B z.2 * D) * (Ar a * Ar z.1)) = 0 := fun a b s => by
    have := congrFun (h (lastK (m + 1))) (sn (sn (R a) b) s)
    rw [bond_last (L := m + 1), Pi.zero_apply] at this
    rw [← this]
    refine Finset.sum_congr rfl fun z _ => ?_
    congr 1
    have e := congrFun (hB z.2) (sn (R a) z.1)
    rw [← e]
    simp only [mps, LinearMap.coe_mk, AddHom.coe_mk, R, amp_sn, amp_ones, D, Matrix.mul_assoc]
  obtain ⟨X, hX⟩ : ∃ X, ∀ d, B d * D = Ar d * X := ⟨_, step_alg _ key⟩
  have hBd : ∀ d, B d = Ar d * X * D := fun d => by
    rw [← hX d, Matrix.mul_assoc, Ar_one_pow_sq, Matrix.mul_one]
  refine ⟨X * D, funext fun σ => ?_⟩
  rw [← sn_init σ]
  have e := congrFun (hB (σ (Fin.last (m + 2)))) (Fin.init σ)
  simp only [mps, LinearMap.coe_mk, AddHom.coe_mk] at e ⊢
  rw [← e, amp_sn, hBd]
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

theorem mem_range_of_bonds : ∀ (m : ℕ) (ψ : St (m + 2)),
    (∀ k : Fin (m + 2 - 1), bond (site k) (site' k) ψ = 0) → ∃ B, mps (m + 2) B = ψ
  | 0, ψ, h => base ψ h
  | m + 1, ψ, h => step m (mem_range_of_bonds m) ψ h

/-- **The ground space of the open spin-1 AKLT chain of length `L ≥ 2` is exactly the
space of valence-bond (MPS) states** `{σ ↦ tr(B A_{σ₀} ⋯ A_{σ_{L−1}})}`. -/
theorem ground_eq_range (hL : 2 ≤ L) : ground L = LinearMap.range (mps L) := by
  obtain ⟨m, rfl⟩ : ∃ m, L = m + 2 := ⟨L - 2, by omega⟩
  apply le_antisymm
  · intro ψ hψ
    obtain ⟨B, hB⟩ := mem_range_of_bonds m ψ ((H_eq_zero_iff ψ).1 hψ)
    exact ⟨B, hB⟩
  · rintro _ ⟨B, rfl⟩
    exact H_mps B

/-- **Main theorem.** For every `L ≥ 2` the ground (zero-energy) space of the open spin-1 AKLT
chain `H = Σ_{k<L−1} P₂(k,k+1)` has dimension exactly `4`. -/
theorem finrank_ground (hL : 2 ≤ L) : Module.finrank ℝ (ground L) = 4 := by
  rw [ground_eq_range hL, LinearMap.finrank_range_of_inj (mps_injective hL)]
  simp [Module.finrank_matrix]

/-- Equivalently: the joint kernel of all bond projectors is 4-dimensional. -/
theorem finrank_joint_kernel (hL : 2 ≤ L) :
    Module.finrank ℝ
      (⨅ k : Fin (L - 1), LinearMap.ker (bondL (site k) (site' k)) : Submodule ℝ (St L)) = 4 := by
  have : (⨅ k : Fin (L - 1), LinearMap.ker (bondL (site k) (site' k)) : Submodule ℝ (St L))
      = ground L := by
    ext ψ
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, ground]
    rw [H_eq_zero_iff]; rfl
  rw [this, finrank_ground hL]

end APEX.AKLT.GroundSpace

