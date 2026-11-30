import APEX.Cosmology.ShellKernel
import APEX.Archive.W083
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# FBS3R-W083#0, #2 — closure (*Field Reconstruction and Curvature Identifiability …*)

## #0 (null space of `q` spherical maps), sector-block model
The complete band `H_{≤L}` is modelled by its polynomial representation (paper eq. (poly)):
`Field L = Π_{(ℓ,m), ℓ≤L} ℝ[t]_{≤ L−ℓ}`; `q` shells observe sector `(ℓ,m)` through
`shellObs ℓ (L−ℓ) χ : p ↦ ((sin χ_j)^ℓ p(cos χ_j))_j` (`APEX.Cosmology.ShellKernel`).
The identification of this model with the Gegenbauer basis of `S³` harmonics is the (B-class)
modelling step and is *not* formalised.
* `mem_ker_blockObs`: kernel = sectorwise multiples of `P_q(t) = ∏(t − cos χ_j)`.
* `finrank_ker_sphericalMaps`: `dim ker = N_{L−q}` if `q ≤ L`, `0` if `q ≥ L+1`, with
  `N_j = (j+1)(j+2)(2j+3)/6` (`N_eq_sum_sq`: `N_j = Σ_{n≤j}(n+1)²`).
* `finrank_field`: `dim H_{≤L} = N_L`; `finrank_range_blockObs`: rank `N_L − N_{L−q}`.
* `target_false_at_succ`: the `CLOSURE_PLAN` wording (`q ≤ L+1`, `ℕ`-subtraction `N (L − q)`)
  is false at `q = L+1` (`L = 0, q = 1`: kernel `0`, `N 0 = 1`); the corrected statement is above.
## #2 (profiled Fisher information is zero)
* `profiled_fisher_zero`: for `I = Jᵀ W J` (`J` of size `n × (k+1)`, any `W`), if the `χ`-score
  column lies in the span of the nuisance columns and the nuisance block is invertible, then the
  Schur complement `I₀₀ − I₀ₙ I_{nn}⁻¹ I_{n0}` is `0`.
* `profiled_fisher_zero_posDef`: same with the natural hypotheses `W ≻ 0`, nuisance columns
  independent.
* `profiled_fisher_zero_triangular`: the paper's situation — for every `χ ∈ (0,π)`, `M(χ)` upper
  triangular with positive diagonal, any score, any `W ≻ 0`: profiled information `= 0`.
  Together with `APEX.Archive.W083.exact_local_degeneracy` this is Thm 6.
-/

namespace APEX.Archive.W083b

open Polynomial Module Matrix APEX.Cosmology

noncomputable section

/-! ## W083#0: null space of `q` spherical maps in the sector-block model -/

/-- Angular sectors `(ℓ, m)`, `0 ≤ ℓ ≤ L`, `2ℓ + 1` values of `m`. -/
abbrev Sec (L : ℕ) := Σ ℓ : Fin (L + 1), Fin (2 * (ℓ : ℕ) + 1)

/-- Complete band `H_{≤L}` in the polynomial representation (paper eq. (poly)):
one radial polynomial `p_{ℓm}` of degree `≤ L − ℓ` per sector. -/
abbrev Field (L : ℕ) := (s : Sec L) → degreeLT ℝ (L - (s.1 : ℕ) + 1)

/-- Observation by `q` concentric shells: in sector `(ℓ, m)` the shell map `shellObs ℓ (L − ℓ) χ`,
`p ↦ (sin χ_j)^ℓ p(cos χ_j)`. -/
def blockObs (L q : ℕ) (χ : Fin q → ℝ) : Field L →ₗ[ℝ] (Sec L → Fin q → ℝ) :=
  LinearMap.pi fun s => shellObs (s.1 : ℕ) (L - (s.1 : ℕ)) χ ∘ₗ LinearMap.proj s

theorem blockObs_apply (L q : ℕ) (χ : Fin q → ℝ) (x : Field L) (s : Sec L) :
    blockObs L q χ x s = shellObs (s.1 : ℕ) (L - (s.1 : ℕ)) χ (x s) := rfl

/-- **Paper Thm (complete shell null space), block form**: `x ∈ ker B_q` iff every sector
polynomial is divisible by the nodal polynomial `P_q(t) = ∏_j (t − cos χ_j)`. -/
theorem mem_ker_blockObs (L q : ℕ) {χ : Fin q → ℝ} (h : GoodShells χ) (x : Field L) :
    x ∈ LinearMap.ker (blockObs L q χ) ↔ ∀ s, (∏ i, (X - C (Real.cos (χ i)))) ∣ (x s : ℝ[X]) := by
  rw [LinearMap.mem_ker, funext_iff]
  exact forall_congr' fun s => by
    show blockObs L q χ x s = (0 : Fin q → ℝ) ↔ _
    rw [blockObs_apply, ← LinearMap.mem_ker, mem_ker_shellObs _ _ h]

/-- The kernel splits sector by sector. -/
def kerEquiv (L q : ℕ) (χ : Fin q → ℝ) :
    LinearMap.ker (blockObs L q χ) ≃ₗ[ℝ]
      ((s : Sec L) → LinearMap.ker (shellObs (s.1 : ℕ) (L - (s.1 : ℕ)) χ)) where
  toFun x s := ⟨x.1 s, by
    rw [LinearMap.mem_ker, ← blockObs_apply]
    exact congrFun (LinearMap.mem_ker.1 x.2) s⟩
  invFun y := ⟨fun s => (y s).1, by
    rw [LinearMap.mem_ker]; funext s
    rw [blockObs_apply]; exact LinearMap.mem_ker.1 (y s).2⟩
  map_add' x y := rfl
  map_smul' c x := rfl
  left_inv x := rfl
  right_inv y := rfl

/-- `S(j) = Σ_{ℓ=0}^{j} (2ℓ+1)(j − ℓ + 1)`. -/
def S (j : ℕ) : ℕ := ∑ ℓ ∈ Finset.range (j + 1), (2 * ℓ + 1) * (j - ℓ + 1)

/-- `N_j = (j+1)(j+2)(2j+3)/6`. -/
def N (j : ℕ) : ℕ := (j + 1) * (j + 2) * (2 * j + 3) / 6

theorem sum_odd (j : ℕ) : ∑ ℓ ∈ Finset.range (j + 1), (2 * ℓ + 1) = (j + 1) ^ 2 := by
  induction j with
  | zero => simp
  | succ j ih => rw [Finset.sum_range_succ, ih]; ring

theorem S_succ (j : ℕ) : S (j + 1) = S j + (j + 2) ^ 2 := by
  unfold S
  rw [Finset.sum_range_succ]
  have h : ∀ ℓ ∈ Finset.range (j + 1), (2 * ℓ + 1) * (j + 1 - ℓ + 1)
      = (2 * ℓ + 1) * (j - ℓ + 1) + (2 * ℓ + 1) := by
    intro ℓ hℓ
    rw [Finset.mem_range] at hℓ
    rw [show j + 1 - ℓ + 1 = (j - ℓ + 1) + 1 by omega, mul_add, mul_one]
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, sum_odd, show j + 1 - (j + 1) + 1 = 1 by omega]
  ring

theorem six_S (j : ℕ) : 6 * S j = (j + 1) * (j + 2) * (2 * j + 3) := by
  induction j with
  | zero => simp [S]
  | succ j ih => rw [S_succ, mul_add, ih]; ring

theorem S_eq_N (j : ℕ) : S j = N j := by
  rw [N, ← six_S, Nat.mul_div_cancel_left _ (by norm_num)]

/-- `N_j = Σ_{n=0}^{j} (n+1)²` (the paper's definition of `N_j` as `dim H_{≤j}`). -/
theorem N_eq_sum_sq (j : ℕ) : N j = ∑ n ∈ Finset.range (j + 1), (n + 1) ^ 2 := by
  rw [← S_eq_N]
  induction j with
  | zero => simp [S]
  | succ j ih => rw [S_succ, ih, Finset.sum_range_succ (fun n => (n + 1) ^ 2) (j + 1)]

theorem sector_sum (L q : ℕ) :
    ∑ ℓ ∈ Finset.range (L + 1), (2 * ℓ + 1) * (L - ℓ + 1 - q) = if q ≤ L then S (L - q) else 0 := by
  split_ifs with hq
  · obtain ⟨j, rfl⟩ : ∃ j, L = j + q := ⟨L - q, by omega⟩
    rw [show j + q + 1 = (j + 1) + q by omega, Finset.sum_range_add, show j + q - q = j by omega]
    have h2 : ∀ x ∈ Finset.range q, (2 * (j + 1 + x) + 1) * (j + q - (j + 1 + x) + 1 - q) = 0 := by
      intro x hx; have := Finset.mem_range.1 hx
      rw [show j + q - (j + 1 + x) + 1 - q = 0 by omega, mul_zero]
    rw [Finset.sum_eq_zero h2, add_zero]
    unfold S
    refine Finset.sum_congr rfl fun ℓ hℓ => ?_
    rw [Finset.mem_range] at hℓ
    rw [show j + q - ℓ + 1 - q = j - ℓ + 1 by omega]
  · refine Finset.sum_eq_zero fun ℓ hℓ => ?_
    rw [Finset.mem_range] at hℓ
    rw [show L - ℓ + 1 - q = 0 by omega, mul_zero]

theorem finrank_ker_blockObs_sum (L q : ℕ) {χ : Fin q → ℝ} (h : GoodShells χ) :
    finrank ℝ (LinearMap.ker (blockObs L q χ)) =
      ∑ ℓ ∈ Finset.range (L + 1), (2 * ℓ + 1) * (L - ℓ + 1 - q) := by
  have : ∀ s : Sec L, Module.Free ℝ (LinearMap.ker (shellObs (s.1 : ℕ) (L - (s.1 : ℕ)) χ)) :=
    fun s => Module.Free.of_divisionRing ℝ (LinearMap.ker (shellObs (s.1 : ℕ) (L - (s.1 : ℕ)) χ))
  rw [(kerEquiv L q χ).finrank_eq, Module.finrank_pi_fintype]
  simp only [finrank_ker_shellObs _ _ h]
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun ℓ => (2 * ℓ + 1) * (L - ℓ + 1 - q))]

/-- **Exact claim `FBS3R-W083#0` (block model, honest form)**: for `q` distinct non-polar shells,
`dim ker B_q = N_{L−q}` when `q ≤ L`, and `= 0` (the paper's convention `N_j = 0`, `j < 0`)
when `q ≥ L + 1`. -/
theorem finrank_ker_sphericalMaps (L q : ℕ) {χ : Fin q → ℝ} (h : GoodShells χ) :
    finrank ℝ (LinearMap.ker (blockObs L q χ)) = if q ≤ L then N (L - q) else 0 := by
  rw [finrank_ker_blockObs_sum L q h, sector_sum]
  split_ifs <;> simp [S_eq_N]

/-- `CLOSURE_PLAN` form for `q ≤ L`. -/
theorem finrank_ker_sphericalMaps_le (L q : ℕ) (hq : q ≤ L) {χ : Fin q → ℝ} (h : GoodShells χ) :
    finrank ℝ (LinearMap.ker (blockObs L q χ)) = N (L - q) := by
  rw [finrank_ker_sphericalMaps L q h]; simp [hq]

/-- `dim H_{≤L} = N_L`. -/
theorem finrank_field (L : ℕ) : finrank ℝ (Field L) = N L := by
  rw [Module.finrank_pi_fintype]
  simp only [finrank_degreeLT']
  rw [Fintype.sum_sigma]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun ℓ => (2 * ℓ + 1) * (L - ℓ + 1))]
  have := sector_sum L 0
  simp only [Nat.sub_zero, zero_le, ite_true] at this
  rw [this, S_eq_N]

/-- Rank `N_L − N_{L−q}` (`q ≤ L`); full rank `N_L` for `q ≥ L + 1` (reconstruction). -/
theorem finrank_range_blockObs (L q : ℕ) {χ : Fin q → ℝ} (h : GoodShells χ) :
    finrank ℝ (LinearMap.range (blockObs L q χ)) = N L - (if q ≤ L then N (L - q) else 0) := by
  have := LinearMap.finrank_range_add_finrank_ker (blockObs L q χ)
  rw [finrank_field, finrank_ker_sphericalMaps L q h] at this
  omega

/-- The `CLOSURE_PLAN` hypothesis `q ≤ L + 1` with `ℕ`-subtraction is **false** at `q = L + 1`:
for `L = 0`, `q = 1` (one shell at `χ = π/2`) the kernel is `0` but `N (0 − 1) = N 0 = 1`. -/
theorem target_false_at_succ :
    ¬ ∀ (L q : ℕ) (χ : Fin q → ℝ), GoodShells χ → q ≤ L + 1 →
        finrank ℝ (LinearMap.ker (blockObs L q χ)) = N (L - q) := by
  intro hall
  have hg : GoodShells (fun _ : Fin 1 => Real.pi / 2) :=
    ⟨fun a b _ => Subsingleton.elim a b, fun _ => ⟨by positivity, by linarith [Real.pi_pos]⟩⟩
  have := hall 0 1 _ hg le_rfl
  rw [finrank_ker_sphericalMaps 0 1 hg] at this
  simp [N] at this

/-! ## W083#2: profiled Fisher information, general Jacobian -/

/-- Profiled (Schur-complement) information for parameter `0` of a `(k+1) × (k+1)` Fisher
matrix: `I₀₀ − I₀,ₙ I_{n,n}⁻¹ I_{n,0}`. -/
def profiledInfo {k : ℕ} (I : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) : ℝ :=
  I 0 0 - (fun c : Fin k => I 0 c.succ) ⬝ᵥ ((I.submatrix Fin.succ Fin.succ)⁻¹ *ᵥ
    fun c : Fin k => I c.succ 0)

theorem fisher_apply {n m : ℕ} (J : Matrix (Fin n) (Fin m) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (a b : Fin m) : (Jᵀ * W * J) a b = (fun i => J i a) ⬝ᵥ (W *ᵥ fun i => J i b) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- **Exact claim `FBS3R-W083#2` (Fisher part, general form)**: if the Fisher matrix is
`I = Jᵀ W J` and the `χ`-score column `J·e₀` lies in the span of the nuisance columns
`J·e_{c+1}`, then the profiled Fisher information for `χ` is `0` (whenever the nuisance block is
invertible, so that the Schur complement is defined). -/
theorem profiled_fisher_zero {n k : ℕ} (J : Matrix (Fin n) (Fin (k + 1)) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ)
    (hspan : (fun i => J i 0) ∈ Submodule.span ℝ (Set.range fun c : Fin k => fun i => J i c.succ))
    (hG : IsUnit ((Jᵀ * W * J).submatrix Fin.succ Fin.succ).det) :
    profiledInfo (Jᵀ * W * J) = 0 := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hspan
  set Jn : Matrix (Fin n) (Fin k) ℝ := fun i c => J i c.succ
  set j0 : Fin n → ℝ := fun i => J i 0
  have hj0 : j0 = Jn *ᵥ c := by
    rw [← hc]; funext i
    simp [Jn, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  set G := (Jᵀ * W * J).submatrix Fin.succ Fin.succ
  have hGe : G = Jnᵀ * W * Jn := by
    ext a b; simp only [G, Matrix.submatrix_apply, fisher_apply]; rfl
  have hb : (fun a : Fin k => (Jᵀ * W * J) a.succ 0) = G *ᵥ c := by
    funext a
    rw [fisher_apply, hGe, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    show (fun i => Jn i a) ⬝ᵥ (W *ᵥ j0) = _
    rw [hj0]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  have hb' : (fun a : Fin k => (Jᵀ * W * J) 0 a.succ) = j0 ᵥ* (W * Jn) := by
    funext a
    rw [fisher_apply]
    rfl
  have h00 : (Jᵀ * W * J) 0 0 = (j0 ᵥ* (W * Jn)) ⬝ᵥ c := by
    rw [fisher_apply]
    have e : (W *ᵥ j0) = (W * Jn) *ᵥ c := by rw [hj0, Matrix.mulVec_mulVec]
    show j0 ⬝ᵥ (W *ᵥ j0) = _
    rw [e, Matrix.dotProduct_mulVec]
  unfold profiledInfo
  rw [hb, hb', h00]
  show _ - _ ⬝ᵥ (G⁻¹ *ᵥ (G *ᵥ c)) = 0
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hG, Matrix.one_mulVec, sub_self]

/-- Natural sufficient condition for the invertibility hypothesis: positive-definite weight `W`
(e.g. Gaussian `(2ℓ+1)/(2C_ℓ²)`) and linearly independent nuisance columns. -/
theorem profiled_fisher_zero_posDef {n k : ℕ} (J : Matrix (Fin n) (Fin (k + 1)) ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (hW : W.PosDef)
    (hinj : Function.Injective (Matrix.mulVec (fun i (c : Fin k) => J i c.succ)))
    (hspan : (fun i => J i 0) ∈ Submodule.span ℝ (Set.range fun c : Fin k => fun i => J i c.succ)) :
    profiledInfo (Jᵀ * W * J) = 0 := by
  refine profiled_fisher_zero J W hspan ?_
  set Jn : Matrix (Fin n) (Fin k) ℝ := fun i c => J i c.succ
  have hGe : (Jᵀ * W * J).submatrix Fin.succ Fin.succ = Jnᴴ * W * Jn := by
    ext a b; simp only [Matrix.submatrix_apply, fisher_apply, Matrix.conjTranspose_eq_transpose_of_trivial]
    rfl
  rw [hGe]
  exact (isUnit_iff_ne_zero.2 (Matrix.PosDef.det_pos (hW.conjTranspose_mul_mul_same hinj)).ne')

/-- Jacobian `[∂C/∂χ | ∂C/∂P] = [score | M(χ)]`. -/
def jac {N : ℕ} (score : Fin N → ℝ) (Mχ : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin (N + 1)) ℝ :=
  fun i a => Fin.cases (motive := fun _ => ℝ) (score i) (fun c => Mχ i c) a

/-- **Paper form (Thm 6, Fisher part)**: at every interior `χ ∈ (0,π)`, with `M(χ)` upper
triangular with positive diagonal (band-power Jacobian `∂C/∂P = M`), any `χ`-score
`∂C/∂χ` (e.g. `M′(χ)P`) and any positive-definite weight `W`, the profiled Fisher information
`I_χχ − I_χP I_PP⁻¹ I_Pχ` of `I = [score | M]ᵀ W [score | M]` vanishes. -/
theorem profiled_fisher_zero_triangular {N : ℕ} (M : ℝ → Matrix (Fin N) (Fin N) ℝ)
    (htri : ∀ χ i j, j < i → M χ i j = 0) (hdiag : ∀ χ ∈ Set.Ioo 0 Real.pi, ∀ i, 0 < M χ i i)
    (χ : ℝ) (hχ : χ ∈ Set.Ioo 0 Real.pi) (score : Fin N → ℝ) (W : Matrix (Fin N) (Fin N) ℝ)
    (hW : W.PosDef) :
    profiledInfo ((jac score (M χ))ᵀ * W * jac score (M χ)) = 0 := by
  have hdet : (M χ).det ≠ 0 :=
    (APEX.Archive.W083.det_pos_of_triangular _ (htri χ) (hdiag χ hχ)).ne'
  have hU : IsUnit (M χ) := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)
  have hsub : (fun i (c : Fin N) => jac score (M χ) i c.succ) = M χ := rfl
  apply profiled_fisher_zero_posDef _ W hW
  · rw [hsub]; exact Matrix.mulVec_injective_iff_isUnit.2 hU
  · rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨(M χ)⁻¹ *ᵥ score, ?_⟩
    funext i
    have := congrFun (show M χ *ᵥ ((M χ)⁻¹ *ᵥ score) = score by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hU),
        Matrix.one_mulVec]) i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    show _ = score i
    rw [← this]
    simp only [Matrix.mulVec, dotProduct, mul_comm]
    rfl

end

end APEX.Archive.W083b

