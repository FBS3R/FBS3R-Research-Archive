import APEX.Unified.Consistency
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Which structures does exact scale consistency `R ∘ A = A' ∘ R` force?

For each structure: a necessity/sufficiency theorem or a counter-model. These are structural
statements about linear (matrix) models; none of them derives a physical law.

## (a) Conservation laws (linear maps over a field)
* `conserved_pullback`: if `R A = A' R` and `φ' ∘ A' = 0`, then `(φ' ∘ R) ∘ A = 0`.
* `ker_le_of_factor`: if `φ = φ' ∘ R` then `ker R ≤ ker φ`.
* `exists_conserved_factor_iff`: for **surjective** `R`, `R A = A' R` and conserved `φ`
  (`φ ∘ A = 0`): `(∃ φ', φ' ∘ A' = 0 ∧ φ = φ' ∘ R) ↔ ker R ≤ ker φ`.
* Counter-model `invisible_conserved_quantity`: on `ℝ²`, `R = fst`, `A(x,y) = (−x,0)`,
  `A' = −id`: `R A = A' R` holds exactly, `snd` is a nonzero conserved functional of `A`, it does
  not factor through `R`, and the coarse dynamics has no nonzero conserved functional at all.

## (b) Locality (banded matrices on a chain `Fin N`)
* `Banded A`: `A i j = 0` for `|i − j| > 1`. `pow_apply_eq_zero`: `(A^k)_{ij} = 0` for
  `k < |i − j|`. `rowsum_pow_le` / `abs_pow_apply_le`: if `Σ_j |A_ij| ≤ J`, then `|(A^k)_{ij}| ≤ J^k`.
* **`abs_exp_apply_le`** (Lieb–Robinson-type bound): for `t ≥ 0`,
  `|(e^{tA})_{ij}| ≤ (J t)^d / d! · e^{J t}` with `d = |i − j|`.
* `banded_of_block_consistent`: for **contiguous** block sums `R_{b i} = [⌊i/w⌋ = b]`
  (`w > 0`), if `A` is banded and `R A = A' R`, then `A'` is banded.
* Counter-model `noncontiguous_breaks_banded`: the nearest-neighbour hopping `hop01` on 3 sites
  is exactly consistent under the site-relabelling map `Rswap` (1 ↔ 2), and *every* coarse
  `A'` with `Rswap hop01 = A' Rswap` fails to be banded.

## (c) Causal order / geometry
* Counter-model `complete_graph_consistent`: the all-to-all Markov generator on 3 sites (every
  off-diagonal entry nonzero, so no distance or light-cone structure) is exactly consistent
  under the lumping `{0} | {1,2}`: `R e^{tK} = e^{tK'} R` for all `t`. Exact consistency
  therefore does not imply locality, causal order or geometry.

## (d) Effective dynamics (linear maps over a commutative ring, `R J = I`)
* `effective_defect`: `R A − (R A J) R = R A (I − J R)`.
* `intertwiner_eq_effective`: any `A'` with `R A = A' R` equals `R A J`.
* `exists_intertwiner_iff`: `(∃ A', R A = A' R) ↔ R A = R A J R`.
* `effective_consistent_iff_ker`: `R A = R A J R ↔ A (ker R) ⊆ ker R`.

## Caveat
These are necessary/sufficient structural conditions and counter-models in finite-dimensional
linear models. They show what exact scale consistency does and does not entail. They are not a
derivation of any physical law.
-/

open Matrix

namespace APEX.Unified.Emergence

section Conservation
variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- A coarse conserved functional pulls back to a fine conserved functional. -/
theorem conserved_pullback {R : V →ₗ[K] W} {A : V →ₗ[K] V} {A' : W →ₗ[K] W}
    (h : R ∘ₗ A = A' ∘ₗ R) {φ' : W →ₗ[K] K} (hφ' : φ' ∘ₗ A' = 0) : (φ' ∘ₗ R) ∘ₗ A = 0 := by
  rw [LinearMap.comp_assoc, h, ← LinearMap.comp_assoc, hφ', LinearMap.zero_comp]

/-- Necessity: a functional that factors through `R` vanishes on `ker R`. -/
theorem ker_le_of_factor {R : V →ₗ[K] W} {φ : V →ₗ[K] K} {φ' : W →ₗ[K] K}
    (h : φ = φ' ∘ₗ R) : LinearMap.ker R ≤ LinearMap.ker φ := by
  intro x hx
  simp only [LinearMap.mem_ker] at hx ⊢
  rw [h, LinearMap.comp_apply, hx, map_zero]

/-- **Push-forward of conservation laws.** For surjective `R` with `R A = A' R` and a conserved
`φ` (`φ ∘ A = 0`): there is a conserved coarse `φ'` (`φ' ∘ A' = 0`) with `φ = φ' ∘ R`
iff `ker R ⊆ ker φ`. -/
theorem exists_conserved_factor_iff {R : V →ₗ[K] W} {A : V →ₗ[K] V} {A' : W →ₗ[K] W}
    (hR : Function.Surjective R) (h : R ∘ₗ A = A' ∘ₗ R) {φ : V →ₗ[K] K} (hφ : φ ∘ₗ A = 0) :
    (∃ φ' : W →ₗ[K] K, φ' ∘ₗ A' = 0 ∧ φ = φ' ∘ₗ R) ↔ LinearMap.ker R ≤ LinearMap.ker φ := by
  constructor
  · rintro ⟨φ', -, hf⟩; exact ker_le_of_factor hf
  · intro hker
    obtain ⟨S, hS⟩ := LinearMap.exists_rightInverse_of_surjective R (LinearMap.range_eq_top.2 hR)
    have hSR : ∀ y, φ (S (R y)) = φ y := by
      intro y
      have hm : S (R y) - y ∈ LinearMap.ker R := by
        rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply R S, hS, LinearMap.id_apply,
          sub_self]
      have := hker hm
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at this
      exact this
    refine ⟨φ ∘ₗ S, ?_, ?_⟩
    · apply LinearMap.ext; intro w
      have hw : w = R (S w) := by rw [← LinearMap.comp_apply R S, hS, LinearMap.id_apply]
      have e : A' (R (S w)) = R (A (S w)) := by
        rw [← LinearMap.comp_apply A' R, ← h, LinearMap.comp_apply]
      simp only [LinearMap.comp_apply, LinearMap.zero_apply]
      rw [hw, e, hSR, ← LinearMap.comp_apply φ A, hφ, LinearMap.zero_apply]
    · apply LinearMap.ext; intro x
      simp [hSR]

/-! Counter-model: `V = ℝ²`, `W = ℝ`, `R = fst`, `A(x,y) = (−x, 0)`, `A' = −id`.
`R A = A' R`; `φ = snd` is conserved for `A`, but the only conserved coarse functional is `0`. -/

/-- Fine generator `A(x,y) = (−x, 0)`. -/
def cmA : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ := LinearMap.inl ℝ ℝ ℝ ∘ₗ (-LinearMap.fst ℝ ℝ ℝ)

theorem cm_consistent : LinearMap.fst ℝ ℝ ℝ ∘ₗ cmA = (-LinearMap.id) ∘ₗ LinearMap.fst ℝ ℝ ℝ := by
  apply LinearMap.ext; intro x; simp [cmA]

theorem cm_snd_conserved : LinearMap.snd ℝ ℝ ℝ ∘ₗ cmA = 0 := by
  apply LinearMap.ext; intro x; simp [cmA]

theorem cm_coarse_conserved_eq_zero (φ' : ℝ →ₗ[ℝ] ℝ) (h : φ' ∘ₗ (-LinearMap.id) = 0) : φ' = 0 := by
  apply LinearMap.ext; intro x
  have := congrArg (fun f => f (-x)) h
  simpa using this

/-- **Counter-model** (invisible conserved quantity): `snd` is a nonzero conserved functional of
the fine dynamics, exactly consistent with the coarse dynamics, and it is not of the form
`φ' ∘ R` for any coarse functional `φ'` (conserved or not). -/
theorem invisible_conserved_quantity :
    LinearMap.fst ℝ ℝ ℝ ∘ₗ cmA = (-LinearMap.id) ∘ₗ LinearMap.fst ℝ ℝ ℝ ∧
    LinearMap.snd ℝ ℝ ℝ ∘ₗ cmA = 0 ∧ LinearMap.snd ℝ ℝ ℝ ≠ 0 ∧
    (∀ φ' : ℝ →ₗ[ℝ] ℝ, LinearMap.snd ℝ ℝ ℝ ≠ φ' ∘ₗ LinearMap.fst ℝ ℝ ℝ) ∧
    (∀ φ' : ℝ →ₗ[ℝ] ℝ, φ' ∘ₗ (-LinearMap.id) = 0 → φ' = 0) := by
  refine ⟨cm_consistent, cm_snd_conserved, ?_, ?_, cm_coarse_conserved_eq_zero⟩
  · intro h; have := congrArg (fun f => f ((0 : ℝ), (1 : ℝ))) h; simp at this
  · intro φ' h
    have := congrArg (fun f => f ((0 : ℝ), (1 : ℝ))) h
    simp at this

end Conservation

section Effective
variable {K V W : Type*} [CommRing K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- Defect of the effective generator `A'_eff = R A J`: `R A − A'_eff R = R A (I − J R)`. -/
theorem effective_defect (R : V →ₗ[K] W) (A : V →ₗ[K] V) (J : W →ₗ[K] V) :
    R ∘ₗ A - (R ∘ₗ A ∘ₗ J) ∘ₗ R = R ∘ₗ A ∘ₗ (LinearMap.id - J ∘ₗ R) := by
  apply LinearMap.ext; intro x; simp

/-- Any exact intertwiner equals the effective generator `R A J` (when `R J = I`). -/
theorem intertwiner_eq_effective {R : V →ₗ[K] W} {A : V →ₗ[K] V} {J : W →ₗ[K] V}
    (hRJ : R ∘ₗ J = LinearMap.id) {A' : W →ₗ[K] W} (h : R ∘ₗ A = A' ∘ₗ R) :
    A' = R ∘ₗ A ∘ₗ J := by
  rw [← LinearMap.comp_assoc, h, LinearMap.comp_assoc, hRJ, LinearMap.comp_id]

/-- Exact consistency is possible iff `R A = R A J R`. -/
theorem exists_intertwiner_iff {R : V →ₗ[K] W} {A : V →ₗ[K] V} {J : W →ₗ[K] V}
    (hRJ : R ∘ₗ J = LinearMap.id) :
    (∃ A' : W →ₗ[K] W, R ∘ₗ A = A' ∘ₗ R) ↔ R ∘ₗ A = (R ∘ₗ A ∘ₗ J) ∘ₗ R := by
  constructor
  · rintro ⟨A', h⟩
    rw [← intertwiner_eq_effective hRJ h]; exact h
  · intro h; exact ⟨_, h⟩

/-- ... iff `A` maps `ker R` into `ker R`. -/
theorem effective_consistent_iff_ker {R : V →ₗ[K] W} {A : V →ₗ[K] V} {J : W →ₗ[K] V}
    (hRJ : R ∘ₗ J = LinearMap.id) :
    R ∘ₗ A = (R ∘ₗ A ∘ₗ J) ∘ₗ R ↔ ∀ v ∈ LinearMap.ker R, A v ∈ LinearMap.ker R := by
  constructor
  · intro h v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have := congrArg (fun f => f v) h
    simp only [LinearMap.comp_apply, hv, map_zero] at this
    exact this
  · intro h
    apply LinearMap.ext; intro x
    have hk : x - J (R x) ∈ LinearMap.ker R := by
      rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply R J, hRJ, LinearMap.id_apply,
        sub_self]
    have := h _ hk
    rw [LinearMap.mem_ker, map_sub, map_sub, sub_eq_zero] at this
    simpa using this

end Effective

section CompleteGraph
/-! ### Consistency without locality: the complete graph on three sites -/

/-- All-to-all Markov generator on 3 sites (unit rates; columns sum to 0). -/
def Kgen : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => if i = j then -2 else 1

/-- Lumping `{0} | {1,2}` (block sums of probability vectors). -/
def Rlump : Matrix (Fin 2) (Fin 3) ℝ := !![1, 0, 0; 0, 1, 1]

/-- The lumped generator. -/
def Klump : Matrix (Fin 2) (Fin 2) ℝ := !![-2, 1; 2, -1]

theorem Kgen_consistent : Rlump * Kgen = Klump * Rlump := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Rlump, Kgen, Klump, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num

/-- **Counter-model (consistency ⇏ locality / causal order).** The complete-graph generator,
in which every site is directly coupled to every other site (no notion of distance or light
cone), is *exactly* scale-consistent: `R e^{tK} = e^{tK'} R` for all `t`. -/
theorem complete_graph_consistent :
    (∀ i j : Fin 3, i ≠ j → Kgen i j ≠ 0) ∧
    ∀ t : ℝ, Rlump * NormedSpace.exp (t • Kgen) = NormedSpace.exp (t • Klump) * Rlump := by
  refine ⟨fun i j hij => by simp [Kgen, hij], ?_⟩
  exact (APEX.Unified.matrix_mul_exp_iff Rlump Kgen Klump).2 Kgen_consistent

end CompleteGraph

section Locality
/-! ### Banded (nearest-neighbour) generators: a Lieb–Robinson-type entry bound -/
variable {N : ℕ}

/-- Chain distance `|i − j|` on `Fin N`. -/
def sdist {N : ℕ} (i j : Fin N) : ℕ := Int.natAbs ((i : ℤ) - (j : ℤ))

/-- Bandwidth-1 (nearest-neighbour) matrices: `A i j = 0` whenever `|i − j| > 1`. -/
def Banded {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) : Prop := ∀ i j, 1 < sdist i j → A i j = 0

theorem sdist_triangle (i l j : Fin N) : sdist i j ≤ sdist i l + sdist l j := by
  unfold sdist; omega

/-- `(A^k)_{ij} = 0` for `k < |i − j|`: information spreads at most one site per power. -/
theorem pow_apply_eq_zero {A : Matrix (Fin N) (Fin N) ℝ} (hA : Banded A) :
    ∀ k : ℕ, ∀ i j : Fin N, k < sdist i j → (A ^ k) i j = 0 := by
  intro k
  induction k with
  | zero =>
    intro i j h
    have hij : i ≠ j := by rintro rfl; simp [sdist] at h
    simp [Matrix.one_apply_ne hij]
  | succ k ih =>
    intro i j h
    rw [pow_succ, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    by_cases hl : k < sdist i l
    · rw [ih i l hl, zero_mul]
    · have := sdist_triangle i l j
      rw [hA l j (by omega), mul_zero]

/-- Row-sum bound for powers. -/
theorem rowsum_pow_le {A : Matrix (Fin N) (Fin N) ℝ} {J : ℝ} (hJ0 : 0 ≤ J)
    (hJ : ∀ i, ∑ j, |A i j| ≤ J) : ∀ k : ℕ, ∀ i, ∑ j, |(A ^ k) i j| ≤ J ^ k := by
  intro k
  induction k with
  | zero => intro i; simp [Matrix.one_apply, apply_ite abs]
  | succ k ih =>
    intro i
    calc ∑ j, |(A ^ (k + 1)) i j| ≤ ∑ j, ∑ l, |(A ^ k) i l| * |A l j| := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [pow_succ, Matrix.mul_apply]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          simp [abs_mul]
      _ = ∑ l, |(A ^ k) i l| * ∑ j, |A l j| := by
          rw [Finset.sum_comm]; simp [Finset.mul_sum]
      _ ≤ ∑ l, |(A ^ k) i l| * J :=
          Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hJ l) (abs_nonneg _)
      _ = (∑ l, |(A ^ k) i l|) * J := by rw [Finset.sum_mul]
      _ ≤ J ^ k * J := mul_le_mul_of_nonneg_right (ih i) hJ0
      _ = J ^ (k + 1) := by ring

theorem abs_pow_apply_le {A : Matrix (Fin N) (Fin N) ℝ} {J : ℝ} (hJ0 : 0 ≤ J)
    (hJ : ∀ i, ∑ j, |A i j| ≤ J) (k : ℕ) (i j : Fin N) : |(A ^ k) i j| ≤ J ^ k :=
  (Finset.single_le_sum (f := fun j => |(A ^ k) i j|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ j)).trans (rowsum_pow_le hJ0 hJ k i)

/-- Shifted exponential series: `Σ_n [d ≤ n] x^{n−d}/(n−d)! = e^x`. -/
theorem hasSum_shifted_exp (x : ℝ) (d : ℕ) :
    HasSum (fun n : ℕ => if d ≤ n then x ^ (n - d) / (n - d).factorial else 0) (Real.exp x) := by
  rw [← hasSum_nat_add_iff' d]
  have h0 : ∑ i ∈ Finset.range d, (if d ≤ i then x ^ (i - d) / (i - d).factorial else 0) = 0 :=
    Finset.sum_eq_zero fun i hi => by
      have : ¬ d ≤ i := by simpa using Finset.mem_range.1 hi
      simp only [this, ↓reduceIte]
  rw [h0, sub_zero]
  have := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) x
  rw [← Real.exp_eq_exp_ℝ] at this
  convert this using 2 with n
  simp

theorem pow_div_factorial_le (x : ℝ) (hx : 0 ≤ x) {d n : ℕ} (h : d ≤ n) :
    x ^ n / n.factorial ≤ x ^ d / d.factorial * (x ^ (n - d) / (n - d).factorial) := by
  have hf : (d.factorial * (n - d).factorial : ℝ) ≤ n.factorial := by
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos n) (Nat.factorial_mul_factorial_dvd_factorial h)
  have hxn : x ^ n = x ^ d * x ^ (n - d) := by rw [← pow_add, Nat.add_sub_cancel' h]
  rw [div_mul_div_comm, hxn]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hf

/-- **Lieb–Robinson-type bound** for bandwidth-1 generators with row sums `Σ_j |A_ij| ≤ J`:
for `t ≥ 0`, `|(e^{tA})_{ij}| ≤ (J t)^d / d! · e^{J t}` with `d = |i − j|`. -/
theorem abs_exp_apply_le {A : Matrix (Fin N) (Fin N) ℝ} (hA : Banded A) {J : ℝ} (hJ0 : 0 ≤ J)
    (hJ : ∀ i, ∑ j, |A i j| ≤ J) {t : ℝ} (ht : 0 ≤ t) (i j : Fin N) :
    |NormedSpace.exp (t • A) i j| ≤
      (J * t) ^ sdist i j / (sdist i j).factorial * Real.exp (J * t) := by
  let : NormedRing (Matrix (Fin N) (Fin N) ℝ) := Matrix.linftyOpNormedRing
  let : NormedAlgebra ℝ (Matrix (Fin N) (Fin N) ℝ) := Matrix.linftyOpNormedAlgebra
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A)
  have hij : HasSum (fun n : ℕ => (((n.factorial : ℝ)⁻¹) • (t • A) ^ n) i j)
      (NormedSpace.exp (t • A) i j) := by
    have hc : Continuous (fun M : Matrix (Fin N) (Fin N) ℝ => M i j) :=
      (continuous_apply j).comp (continuous_apply i)
    exact h.map (Matrix.entryAddMonoidHom ℝ i j) hc
  set d := sdist i j
  have hb := (hasSum_shifted_exp (J * t) d).mul_left ((J * t) ^ d / d.factorial)
  refine hij.norm_le_of_bounded hb fun n => ?_
  rw [smul_pow, smul_smul, Matrix.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul]
  by_cases hn : d ≤ n
  · simp only [hn, ↓reduceIte]
    have hJt : 0 ≤ J * t := mul_nonneg hJ0 ht
    calc |(n.factorial : ℝ)⁻¹ * t ^ n| * |(A ^ n) i j| ≤ ((n.factorial : ℝ)⁻¹ * t ^ n) * J ^ n := by
          rw [abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (abs_pow_apply_le hJ0 hJ n i j) (by positivity)
      _ = (J * t) ^ n / n.factorial := by rw [mul_pow]; field_simp
      _ ≤ _ := pow_div_factorial_le _ hJt hn
  · simp only [hn, ↓reduceIte]
    rw [mul_zero, pow_apply_eq_zero hA n i j (by omega), abs_zero, mul_zero]

/-! ### Coarse-graining by contiguous block sums preserves bandedness -/

/-- Block-sum coarse-graining of `n` contiguous blocks of width `w`: `R_{b i} = [⌊i/w⌋ = b]`. -/
def Rblk (n w : ℕ) : Matrix (Fin n) (Fin (n * w)) ℝ :=
  Matrix.of fun b i => if (i : ℕ) / w = b then 1 else 0

/-- **Positive result.** If `A` is nearest-neighbour and `R A = A' R` for contiguous block sums,
then the coarse generator `A'` is nearest-neighbour. -/
theorem banded_of_block_consistent {n w : ℕ} (hw : 0 < w) {A : Matrix (Fin (n * w)) (Fin (n * w)) ℝ}
    (hA : Banded A) {A' : Matrix (Fin n) (Fin n) ℝ} (h : Rblk n w * A = A' * Rblk n w) :
    Banded A' := by
  intro b c hbc
  have hcw : (c : ℕ) * w < n * w := Nat.mul_lt_mul_of_pos_right c.2 hw
  let i0 : Fin (n * w) := ⟨c * w, hcw⟩
  have hi0 : (i0 : ℕ) / w = c := Nat.mul_div_cancel _ hw
  have h1 := congrFun (congrFun h b) i0
  have hr : (A' * Rblk n w) b i0 = A' b c := by
    simp only [Matrix.mul_apply, Rblk, Matrix.of_apply, hi0, mul_ite, mul_one, mul_zero]
    simp_rw [← Fin.ext_iff]
    simp
  have hl : (Rblk n w * A) b i0 = 0 := by
    simp only [Matrix.mul_apply, Rblk, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with hib
    · apply hA
      have e1 : (b : ℕ) * w ≤ i := by rw [← hib]; exact Nat.div_mul_le_self _ _
      have e2 : (i : ℕ) < (b : ℕ) * w + w := by
        rw [← hib]; exact Nat.lt_div_mul_add hw
      have hbc' : (c : ℕ) + 2 ≤ b ∨ (b : ℕ) + 2 ≤ c := by unfold sdist at hbc; omega
      have key : (c : ℕ) * w + 2 * w ≤ b * w ∨ (b : ℕ) * w + 2 * w ≤ c * w := by
        rcases hbc' with h' | h'
        · left; nlinarith
        · right; nlinarith
      unfold sdist
      show 1 < Int.natAbs ((i : ℤ) - ((c * w : ℕ) : ℤ))
      generalize (b : ℕ) * w = P at e1 e2 key
      generalize (c : ℕ) * w = Q at key ⊢
      omega
    · rfl
  rw [← hr, ← h1, hl]

/-! Counter-model: a non-contiguous (site-reordering) coarse-graining destroys locality. -/

/-- Nearest-neighbour hopping between sites 0 and 1 of a 3-site chain. -/
def hop01 : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 1, 0, 0; 0, 0, 0]
/-- Hopping between sites 0 and 2 (not nearest-neighbour). -/
def hop02 : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 1; 0, 0, 0; 1, 0, 0]
/-- The (lumping, CPTP-like stochastic) coarse-graining that relabels sites `1 ↔ 2`. -/
def Rswap : Matrix (Fin 3) (Fin 3) ℝ := !![1, 0, 0; 0, 0, 1; 0, 1, 0]

theorem hop01_banded : Banded hop01 := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [sdist] at h ⊢ <;> simp [hop01]

theorem Rswap_consistent : Rswap * hop01 = hop02 * Rswap := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Rswap, hop01, hop02, Matrix.mul_apply, Fin.sum_univ_succ]

theorem Rswap_mul_self : Rswap * Rswap = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Rswap, Matrix.mul_apply, Fin.sum_univ_succ]

/-- **Counter-model.** `hop01` is nearest-neighbour and exactly consistent under the
(non-contiguous) coarse-graining `Rswap`, but *every* coarse `A'` with `Rswap hop01 = A' Rswap`
is not nearest-neighbour. -/
theorem noncontiguous_breaks_banded :
    Banded hop01 ∧ Rswap * hop01 = hop02 * Rswap ∧
    ∀ A' : Matrix (Fin 3) (Fin 3) ℝ, Rswap * hop01 = A' * Rswap → ¬ Banded A' := by
  refine ⟨hop01_banded, Rswap_consistent, fun A' hA' hb => ?_⟩
  have e : A' = hop02 := by
    calc A' = A' * Rswap * Rswap := by rw [Matrix.mul_assoc, Rswap_mul_self, Matrix.mul_one]
      _ = hop02 * Rswap * Rswap := by rw [← hA', Rswap_consistent]
      _ = hop02 := by rw [Matrix.mul_assoc, Rswap_mul_self, Matrix.mul_one]
  subst e
  have := hb 0 2 (by simp [sdist])
  simp [hop02] at this

end Locality

end APEX.Unified.Emergence

