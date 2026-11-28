import APEX.YM.AveragedPoincare
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Finite speed of the cube chain (hexagon 2610.00341v7, Lemma 63), and Theorem 64 given only BP

**Scope.** This file discharges the finite-speed (locality) input of Theorem 64, which
`AveragedPoincare.cov_bound` takes as the hypothesis `δ t`. **It does not prove the averaged
condition `BP(n, ϖ)` for the Wilson measure, and it proves no Yang–Mills mass gap.** BP for
the Wilson measure, uniformly along the continuum tuning, remains open. The step from
covariance decay to a transfer-matrix gap (reflection positivity / OS reconstruction) is not
redone here; see `AveragedPoincare.transfer_gap_iff_decay`.

## 1. Abstract locality (`section Abstract`)
`Locality P` packages the following. There are subspaces `dep W` of vectors that depend only on
the coordinates `W ⊆ V`. A move `P x` fixes every vector that does not depend on its cube
`C x`, and maps `dep W` into `dep (W ∪ R x)`, where `R x` is its read region. Moves `x, y` are
*linked* if `R x ∩ C y ≠ ∅`.
* `wordOp_mem`: dependence propagation. If `f ∈ dep S` and the word `w` (a product of moves)
  contains no linked chain of `k+1` moves starting at `S`, then `w f` depends only on the
  region swept by the shorter chains. `region_sub_reach`: that region lies in the
  deterministic `k`-step light cone `reach S k`.
* `chain_pow_apply`: `𝒦^t f = |X|^{-t} Σ_{words w of length t} w f`.
* `local_part_bound`: suppose every move touching `S_g` misses `reach S_f k`. Then
  `|⟪𝒦^t f, (I-𝒦) g⟫| ≤ ‖f‖ ‖g‖ · N_g · #{words with a chain of k+1 moves} / |X|^{t+1}`.
  `local_part_eq_zero` gives the exact version: the inner product vanishes when `k = t`.
* `mass_le`: chain counting. If every move is linked to at most `q` moves, the total
  number of chains of `j+1` moves over all words of length `t` is at most
  `C(t, j+1) · N_S · q^j · |X|^{t-j-1}`. This is the discrete binomial analogue of the Poisson
  count `(qτ)^m/m!`.
* `local_part_count`: `|⟪𝒦^t f, (I-𝒦) g⟫| ≤ ‖f‖‖g‖ N_f N_g q^k C(t,k+1) / |X|^{k+2}`.
* `cov_decay`: feeds the above into `cov_bound`, giving
  `|Cov(f,g)| ≤ e^{-ϖT/(w|X|)} ‖f-ωf‖‖g-ωg‖ + ‖f‖‖g‖ N_f N_g q^k C(T,k+2)/|X|^{k+2}`.
  `cov_decay_poisson` is the Poisson form, with `τ = T/|X|`, giving `… q^k τ^{k+2}/(k+2)!`.
  `cov_decay_exp` takes `T = ⌊(k+2)|X|/(e²q)⌋` and gives
  `|Cov| ≤ e^{ϖ/(w|X|)} e^{-ϖ(k+2)/(w e² q)} ‖f-ωf‖‖g-ωg‖ + (N_f N_g/q²) e^{-(k+2)} ‖f‖‖g‖`.

Norms here are `ℓ²`/`L²(μ)` norms, which are at most the sup norms.

## 2. Torus geometry (`section Torus`)
Sites are `(ℤ/Mℤ)^d`. The cubes are `x + [0,n)^d` and the read regions `x + [-1,n]^d`; the
coordinates are `Site × κ`.
* `card_linked_le_cube` / `TorusGeom.card_linked_le`: `#linked ≤ (2n+1)^d`.
  `two_mul_add_one_pow_four` gives `(2n+1)^4 = q_n n^4`, with `q_n = (2+1/n)^4`.
* `TorusGeom.reach_offset`: the light cone satisfies `reach S j ⊆ S + [-jn, jn]^d`.
  `TorusGeom.sep_of_farApart`: supports at sup-distance `> (k+1)n` satisfy the separation
  hypothesis.
* `TorusGeom.cov_decay`, `cov_decay_torus4`: the covariance bound, with
  `q = (2n+1)^d`, resp. `q_n n^4`.

## 3. A concrete instance: heat-bath moves of a finite-spin Gibbs measure (`section Gibbs`)
The spin space `A` is finite, and the weight `μ > 0` lives on `A^V`. A function `φ ∈ L²(μ)`
is represented by `√μ φ ∈ ℓ²(A^V)`. The conditional expectation `P_C` becomes the kernel
operator with symmetric kernel `√μ(σ)√μ(τ)/Z_C(σ)` on `{τ = σ off C}`.
* `gibbs_projections`: the `P_C` are orthogonal projections fixing `√(μ/Σμ)`. This proves the
  `Projections` hypothesis.
* `gibbsLocality`: if `μ = a_x b_x`, with `a_x` independent of `C x` and `b_x` depending only
  on `R x`, the heat-bath moves form a `Locality`. `LocalSpec.ofFactors` covers products
  of local factors in which every factor meeting `C x` is supported in `R x`.
* `inner_emb`, `emb_mem`: `⟪emb φ, emb ψ⟫ = E_μ[φ̄ψ]`, and locality of `φ` transfers.
* `gibbs_cov_decay_torus4`: for such a Gibbs measure on `(ℤ/Mℤ)^4` with cube moves, the
  **only remaining hypothesis is BP** (`hP`), and the conclusion is covariance decay
  `e^{-c·dist}`, uniform in `M`.

**What this does not cover.** The Wilson measure has spins in `SU(N)`, a compact group, not a
finite set. The Gibbs instance here is finite-spin only. Its algebra transfers verbatim to
conditional expectations on `L²(SU(N)^{links})`, but that analytic setting is not formalized.
BP itself is not proved for any measure here, except the trivial `meanProj` example in
`AveragedPoincare`.
-/

open scoped InnerProductSpace
open Finset

namespace APEX.YM.FiniteSpeed

set_option linter.unusedSectionVars false

open APEX.YM.AveragedPoincare

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Locality of the moves.** `dep W` is the subspace of vectors ("functions") that depend only
on the coordinates in `W`; the move `P x` changes only the coordinates in `C x` and reads only
those in `R x`: a vector not depending on `C x` is fixed, and a vector depending on `W` is
mapped to one depending on `W ∪ R x`. -/
structure Locality (P : ι → E →L[ℂ] E) where
  dep : Finset V → Submodule ℂ E
  mono : ∀ {W W' : Finset V}, W ⊆ W' → dep W ≤ dep W'
  C : ι → Finset V
  R : ι → Finset V
  fixes : ∀ {W : Finset V} {u : E} (x : ι), u ∈ dep W → Disjoint W (C x) → P x u = u
  moves : ∀ {W : Finset V} {u : E} (x : ι), u ∈ dep W → P x u ∈ dep (W ∪ R x)

variable {P : ι → E →L[ℂ] E} (L : Locality (V := V) P)

/-- The product of the moves of a word; `w 0` is applied **last**. -/
noncomputable def wordOp (P : ι → E →L[ℂ] E) : {t : ℕ} → (Fin t → ι) → E →L[ℂ] E
  | 0, _ => ContinuousLinearMap.id ℂ E
  | _ + 1, w => (P (w 0)).comp (wordOp P (Fin.tail w))

lemma wordOp_cons {t : ℕ} (x : ι) (w : Fin t → ι) :
    wordOp P (Fin.cons x w : Fin (t + 1) → ι) = (P x).comp (wordOp P w) := by
  simp [wordOp, Fin.tail_cons]

/-- `x` is *linked* to `y` if the move at `y` changes a coordinate read by `x`. -/
def Locality.Linked (x y : ι) : Prop := (L.R x ∩ L.C y).Nonempty

instance (x y : ι) : Decidable (L.Linked x y) := by unfold Locality.Linked; infer_instance

/-- `ends S w j y`: number of linked chains of `j+1` moves in the word `w` (in the order of
application) that start with a move whose `C` meets `S` and end with a move equal to `y`. -/
def ends (S : Finset V) : {t : ℕ} → (Fin t → ι) → ℕ → ι → ℕ
  | 0, _, _, _ => 0
  | _ + 1, w, 0, y => ends S (Fin.tail w) 0 y + if y = w 0 ∧ (S ∩ L.C (w 0)).Nonempty then 1 else 0
  | _ + 1, w, j + 1, y => ends S (Fin.tail w) (j + 1) y +
      if y = w 0 then ∑ e, ends S (Fin.tail w) j e * (if L.Linked e (w 0) then 1 else 0) else 0

/-- The dependence region of a word with chains of at most `k` moves. -/
def region (S : Finset V) {t : ℕ} (w : Fin t → ι) (k : ℕ) : Finset V :=
  S ∪ ((range k ×ˢ univ).filter (fun p : ℕ × ι => ends L S w p.1 p.2 ≠ 0)).biUnion
    (fun p => L.R p.2)

lemma ends_tail_le (S : Finset V) {t : ℕ} (w : Fin (t + 1) → ι) (j : ℕ) (y : ι) :
    ends L S (Fin.tail w) j y ≤ ends L S w j y := by
  cases j <;> simp [ends]

lemma region_tail_sub (S : Finset V) {t : ℕ} (w : Fin (t + 1) → ι) (k : ℕ) :
    region L S (Fin.tail w) k ⊆ region L S w k := by
  intro v hv
  simp only [region, mem_union, mem_biUnion, mem_filter, mem_product, mem_range, mem_univ,
    and_true] at hv ⊢
  rcases hv with hv | ⟨p, ⟨hp, hne⟩, hv⟩
  · exact Or.inl hv
  · exact Or.inr ⟨p, ⟨hp, fun h0 => hne (Nat.le_zero.mp (h0 ▸ ends_tail_le L S w p.1 p.2))⟩, hv⟩

lemma R_sub_region (S : Finset V) {t : ℕ} (w : Fin t → ι) {k j : ℕ} (hj : j < k) {y : ι}
    (hy : ends L S w j y ≠ 0) : L.R y ⊆ region L S w k := by
  intro v hv
  simp only [region, mem_union, mem_biUnion, mem_filter, mem_product, mem_range, mem_univ,
    and_true]
  exact Or.inr ⟨(j, y), ⟨hj, hy⟩, hv⟩

/-- **Dependence propagation.** If `f` depends only on `S` and the word `w` contains no linked
chain of `k` moves starting at `S`, then `w f` depends only on the region of chains of fewer
than `k` moves. -/
theorem wordOp_mem (S : Finset V) {f : E} (hf : f ∈ L.dep S) (k : ℕ) :
    ∀ {t : ℕ} (w : Fin t → ι), (∀ y, ends L S w k y = 0) →
      wordOp P w f ∈ L.dep (region L S w k) := by
  intro t
  induction t with
  | zero =>
    intro w _
    exact L.mono subset_union_left (by simpa [wordOp] using hf)
  | succ t ih =>
    intro w hw
    have htail : ∀ y, ends L S (Fin.tail w) k y = 0 := fun y =>
      Nat.le_zero.mp (hw y ▸ ends_tail_le L S w k y)
    have hu := ih (Fin.tail w) htail
    have hrw : wordOp P w f = P (w 0) (wordOp P (Fin.tail w) f) := by
      conv_lhs => rw [← Fin.cons_self_tail w]
      rw [wordOp_cons]; rfl
    rw [hrw]
    by_cases hdis : Disjoint (region L S (Fin.tail w) k) (L.C (w 0))
    · rw [L.fixes (w 0) hu hdis]
      exact L.mono (region_tail_sub L S w k) hu
    · -- the move at `w 0` is activated: `R (w 0)` joins the region
      have hR : L.R (w 0) ⊆ region L S w k := by
        rw [Finset.not_disjoint_iff] at hdis
        obtain ⟨v, hv1, hv2⟩ := hdis
        simp only [region, mem_union, mem_biUnion, mem_filter, mem_product, mem_range,
          mem_univ, and_true] at hv1
        rcases hv1 with hvS | ⟨⟨j, y⟩, ⟨hj, hy⟩, hvR⟩
        · -- a chain of one move
          have h0 : ends L S w 0 (w 0) ≠ 0 := by
            have : (S ∩ L.C (w 0)).Nonempty := ⟨v, mem_inter.mpr ⟨hvS, hv2⟩⟩
            simp [ends, this]
          rcases Nat.eq_zero_or_pos k with hk | hk
          · exact absurd (hk ▸ hw (w 0)) h0
          · exact R_sub_region L S w hk h0
        · -- extend a chain of `j+1` moves ending at `y`
          have hlink : L.Linked y (w 0) := ⟨v, mem_inter.mpr ⟨hvR, hv2⟩⟩
          dsimp only at hj hy
          have h1 : ends L S w (j + 1) (w 0) ≠ 0 := by
            have hpos : 0 < ∑ e, ends L S (Fin.tail w) j e * (if L.Linked e (w 0) then 1 else 0) := by
              refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun e => ends L S (Fin.tail w) j e *
                (if L.Linked e (w 0) then 1 else 0)) (fun _ _ => Nat.zero_le _) (mem_univ y))
              simp only [hlink, ite_true, mul_one]
              omega
            have heq : ends L S w (j + 1) (w 0) = ends L S (Fin.tail w) (j + 1) (w 0) +
                ∑ e, ends L S (Fin.tail w) j e * (if L.Linked e (w 0) then 1 else 0) := by
              conv_lhs => rw [← Fin.cons_self_tail w]
              simp [ends]
            omega
          have hjk : j + 1 < k := by
            rcases Nat.lt_or_ge (j + 1) k with h | h
            · exact h
            · have : j + 1 = k := by omega
              exact absurd (this ▸ hw (w 0)) h1
          exact R_sub_region L S w hjk h1
      exact L.mono (union_subset (region_tail_sub L S w k) hR) (L.moves (w 0) hu)

/-! ### The deterministic light cone -/

/-- Coordinates reachable from `S` by linked chains of at most `j` moves. -/
def reach (S : Finset V) : ℕ → Finset V
  | 0 => S
  | j + 1 => reach S j ∪ (univ.filter (fun x => (reach S j ∩ L.C x).Nonempty)).biUnion L.R

lemma reach_succ_sub (S : Finset V) (j : ℕ) : reach L S j ⊆ reach L S (j + 1) := by
  intro v hv; simp only [reach]; exact mem_union_left _ hv

lemma reach_mono (S : Finset V) {j k : ℕ} (h : j ≤ k) : reach L S j ⊆ reach L S k := by
  induction h with
  | refl => exact subset_rfl
  | step _ ih => exact ih.trans (reach_succ_sub L S _)

lemma R_sub_reach (S : Finset V) {j : ℕ} {x : ι} (hx : (reach L S j ∩ L.C x).Nonempty) :
    L.R x ⊆ reach L S (j + 1) := by
  intro v hv
  simp only [reach, mem_union, mem_biUnion, mem_filter, mem_univ, true_and]
  exact Or.inr ⟨x, hx, hv⟩

lemma ends_cons_zero (S : Finset V) {t : ℕ} (x : ι) (w : Fin t → ι) (y : ι) :
    ends L S (Fin.cons x w : Fin (t + 1) → ι) 0 y =
      ends L S w 0 y + if y = x ∧ (S ∩ L.C x).Nonempty then 1 else 0 := by
  simp [ends]

lemma ends_cons_succ (S : Finset V) {t : ℕ} (x : ι) (w : Fin t → ι) (j : ℕ) (y : ι) :
    ends L S (Fin.cons x w : Fin (t + 1) → ι) (j + 1) y = ends L S w (j + 1) y +
      if y = x then ∑ e, ends L S w j e * (if L.Linked e x then 1 else 0) else 0 := by
  simp [ends]

/-- Every chain of `j+1` moves stays in the deterministic light cone `reach (j+1)`. -/
theorem R_sub_reach_of_ends (S : Finset V) :
    ∀ {t : ℕ} (w : Fin t → ι) (j : ℕ) (y : ι), ends L S w j y ≠ 0 → L.R y ⊆ reach L S (j + 1) := by
  intro t
  induction t with
  | zero => intro w j y h; cases j <;> simp [ends] at h
  | succ t ih =>
    intro w j y h
    rw [← Fin.cons_self_tail w] at h
    rcases j with _ | j
    · rw [ends_cons_zero] at h
      by_cases h0 : ends L S (Fin.tail w) 0 y = 0
      · rw [h0, zero_add] at h
        split_ifs at h with hc
        · exact R_sub_reach L S (j := 0) (by rw [hc.1]; simpa [reach] using hc.2)
        · exact absurd rfl h
      · exact ih _ 0 y h0
    · rw [ends_cons_succ] at h
      by_cases h0 : ends L S (Fin.tail w) (j + 1) y = 0
      · rw [h0, zero_add] at h
        split_ifs at h with hy
        · obtain ⟨e, -, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
          have he1 : ends L S (Fin.tail w) j e ≠ 0 := fun h' => he (by simp [h'])
          have hl : L.Linked e (w 0) := by
            by_contra hl; exact he (by simp [hl])
          apply R_sub_reach L S (j := j + 1)
          obtain ⟨v, hv⟩ := hl
          rw [mem_inter] at hv
          exact ⟨v, mem_inter.mpr ⟨ih _ j e he1 hv.1, hy ▸ hv.2⟩⟩
        · exact absurd rfl h
      · exact ih _ (j + 1) y h0

theorem region_sub_reach (S : Finset V) {t : ℕ} (w : Fin t → ι) (k : ℕ) :
    region L S w k ⊆ reach L S k := by
  intro v hv
  simp only [region, mem_union, mem_biUnion, mem_filter, mem_product, mem_range, mem_univ,
    and_true] at hv
  rcases hv with hv | ⟨⟨j, y⟩, ⟨hj, hy⟩, hvR⟩
  · exact reach_mono L S (Nat.zero_le k) (by simpa [reach] using hv)
  · exact reach_mono L S hj (R_sub_reach_of_ends L S w j y hy hvR)

/-! ### Expansion of `𝒦^t` over words -/

lemma sum_fun_succ {M : Type*} [AddCommMonoid M] {t : ℕ} (F : (Fin (t + 1) → ι) → M) :
    ∑ w, F w = ∑ x, ∑ v : Fin t → ι, F (Fin.cons x v) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => ι) _ _ (fun p => rfl)).symm

theorem chain_pow_apply (f : E) (t : ℕ) :
    (chain P ^ t) f = ((Fintype.card ι : ℂ)⁻¹) ^ t • ∑ w : Fin t → ι, wordOp P w f := by
  induction t with
  | zero => simp [wordOp]
  | succ t ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, chain_apply, sum_fun_succ]
    simp only [map_smul, map_sum, wordOp_cons, ContinuousLinearMap.comp_apply, smul_smul,
      Finset.smul_sum, pow_succ']

/-! ### Norm bounds for orthogonal projections -/

variable {one : E}

lemma re_inner_proj (h : Projections one P) (x : ι) (u : E) :
    RCLike.re ⟪u, P x u⟫_ℂ = ‖P x u‖ ^ 2 := by
  have : ⟪u, P x u⟫_ℂ = ⟪P x u, P x u⟫_ℂ := by
    conv_lhs => rw [← h.idem x u]
    exact (h.symm x u (P x u)).symm
  rw [this, inner_self_eq_norm_sq]

lemma norm_sq_split (h : Projections one P) (x : ι) (u : E) :
    ‖u - P x u‖ ^ 2 + ‖P x u‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [norm_sub_proj_sq h, inner_sub_right, map_sub, re_inner_proj h, inner_self_eq_norm_sq]
  ring

lemma norm_proj_le (h : Projections one P) (x : ι) (u : E) : ‖P x u‖ ≤ ‖u‖ := by
  have := norm_sq_split h x u
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
    (by nlinarith [sq_nonneg ‖u - P x u‖])

lemma norm_sub_proj_le (h : Projections one P) (x : ι) (u : E) : ‖u - P x u‖ ≤ ‖u‖ := by
  have := norm_sq_split h x u
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
    (by nlinarith [sq_nonneg ‖P x u‖])

lemma norm_wordOp_le (h : Projections one P) (f : E) :
    ∀ {t : ℕ} (w : Fin t → ι), ‖wordOp P w f‖ ≤ ‖f‖ := by
  intro t
  induction t with
  | zero => intro w; simp [wordOp]
  | succ t ih =>
    intro w
    exact (norm_proj_le h (w 0) _).trans (ih (Fin.tail w))

/-! ### The local part `⟪𝒦^t f, (I - 𝒦) g⟫` -/

/-- Moves meeting the support `S`. -/
def touching (S : Finset V) : Finset ι := univ.filter fun x => (S ∩ L.C x).Nonempty

/-- Words containing a linked chain of `k+1` moves starting at `S`. -/
def bad (S : Finset V) (t k : ℕ) : Finset (Fin t → ι) :=
  univ.filter fun w => ∃ y, ends L S w k y ≠ 0

lemma id_sub_chain_apply [Nonempty ι] (g : E) :
    g - chain P g = ((Fintype.card ι : ℂ)⁻¹) • ∑ x, (g - P x g) := by
  rw [chain_apply, Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_smul]

/-- A vector depending on `W` is orthogonal to `g - P_x g` when `x` does not touch `W`. -/
lemma inner_sub_proj_eq_zero (h : Projections one P) {W : Finset V} {u : E} (hu : u ∈ L.dep W)
    (x : ι) (hx : Disjoint W (L.C x)) (g : E) : ⟪u, g - P x g⟫_ℂ = 0 := by
  have hs : ⟪P x u, g⟫_ℂ = ⟪u, P x g⟫_ℂ := h.symm x u g
  rw [inner_sub_right, ← hs, L.fixes x hu hx, sub_self]

/-- **Finite speed (Lemma 63, discrete form).** If `f` depends on `S_f`, `g` on `S_g`, and every
move touching `S_g` misses the `k`-step light cone of `S_f`, then
`|⟪𝒦^t f, (I - 𝒦) g⟫| ≤ ‖f‖ ‖g‖ · #touching(S_g) · #bad(S_f, t, k) / |X|^{t+1}`. -/
theorem local_part_bound [Nonempty ι] (h : Projections one P) {Sf Sg : Finset V} {f g : E}
    (hf : f ∈ L.dep Sf) (hg : g ∈ L.dep Sg) (k t : ℕ)
    (hsep : ∀ x, (Sg ∩ L.C x).Nonempty → Disjoint (reach L Sf k) (L.C x)) :
    ‖⟪(chain P ^ t) f, g - chain P g⟫_ℂ‖ ≤
      ‖f‖ * ‖g‖ * (touching L Sg).card * (bad L Sf t k).card / (Fintype.card ι : ℝ) ^ (t + 1) := by
  have hX : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [chain_pow_apply, id_sub_chain_apply, inner_smul_left, inner_smul_right, sum_inner]
  simp_rw [inner_sum]
  rw [norm_mul, norm_mul, RCLike.norm_conj, norm_pow, norm_inv, Complex.norm_natCast]
  have hterm : ∀ w : Fin t → ι, ∀ x : ι, ‖⟪wordOp P w f, g - P x g⟫_ℂ‖ ≤
      ((if w ∈ bad L Sf t k then 1 else 0) * (if x ∈ touching L Sg then 1 else 0) : ℝ) *
        (‖f‖ * ‖g‖) := by
    intro w x
    by_cases hx : x ∈ touching L Sg
    · by_cases hw : w ∈ bad L Sf t k
      · simp only [hw, hx, ite_true, one_mul]
        exact (norm_inner_le_norm _ _).trans (mul_le_mul (norm_wordOp_le h f w)
          (norm_sub_proj_le h x g) (norm_nonneg _) (norm_nonneg _))
      · simp only [hw, ite_false, zero_mul]
        have hw' : ∀ y, ends L Sf w k y = 0 := by
          intro y; by_contra hy; exact hw (mem_filter.mpr ⟨mem_univ _, y, hy⟩)
        have hx' := hsep x (mem_filter.mp hx).2
        have hmem := L.mono ((region_sub_reach L Sf w k)) (wordOp_mem L Sf hf k w hw')
        rw [inner_sub_proj_eq_zero L h hmem x hx' g, norm_zero]
    · simp only [hx, ite_false, mul_zero, zero_mul]
      have hdis : Disjoint Sg (L.C x) := by
        rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
        exact fun hne => hx (mem_filter.mpr ⟨mem_univ _, hne⟩)
      rw [L.fixes x hg hdis, sub_self, inner_zero_right, norm_zero]
  calc ((Fintype.card ι : ℝ)⁻¹) ^ t * ((Fintype.card ι : ℝ)⁻¹ *
        ‖∑ w : Fin t → ι, ∑ x, ⟪wordOp P w f, g - P x g⟫_ℂ‖)
      ≤ ((Fintype.card ι : ℝ)⁻¹) ^ t * ((Fintype.card ι : ℝ)⁻¹ *
        ∑ w : Fin t → ι, ∑ x, ((if w ∈ bad L Sf t k then 1 else 0) *
          (if x ∈ touching L Sg then 1 else 0) : ℝ) * (‖f‖ * ‖g‖)) := by
        gcongr
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => hterm w x))
    _ = _ := by
        simp_rw [← Finset.sum_mul]
        rw [← Finset.sum_mul_sum, Finset.sum_boole, Finset.sum_boole]
        simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
        rw [inv_pow]
        field_simp
        ring

/-- A chain of `j+1` moves needs at least `j+1` letters. -/
lemma ends_eq_zero_of_le (S : Finset V) :
    ∀ {t : ℕ} (w : Fin t → ι) (j : ℕ) (y : ι), t ≤ j → ends L S w j y = 0 := by
  intro t
  induction t with
  | zero => intro w j y _; cases j <;> simp [ends]
  | succ t ih =>
    intro w j y hj
    rcases j with _ | j
    · omega
    · rw [← Fin.cons_self_tail w, ends_cons_succ, ih _ _ _ (by omega)]
      simp [ih _ j _ (by omega)]

/-- **Exact finite speed.** If every move touching `S_g` misses the `t`-step light cone of `S_f`,
then `⟪𝒦^t f, (I - 𝒦) g⟫ = 0`. -/
theorem local_part_eq_zero [Nonempty ι] (h : Projections one P) {Sf Sg : Finset V} {f g : E}
    (hf : f ∈ L.dep Sf) (hg : g ∈ L.dep Sg) (t : ℕ)
    (hsep : ∀ x, (Sg ∩ L.C x).Nonempty → Disjoint (reach L Sf t) (L.C x)) :
    ⟪(chain P ^ t) f, g - chain P g⟫_ℂ = 0 := by
  have hb : bad L Sf t t = ∅ := by
    ext w; simp [bad, ends_eq_zero_of_le L Sf w t _ le_rfl]
  have := local_part_bound L h hf hg t t hsep
  rw [hb, Finset.card_empty, Nat.cast_zero, mul_zero, zero_div] at this
  exact norm_le_zero_iff.mp this

/-! ### Counting linked chains -/

/-- Total number of linked chains of `j+1` moves starting at `S`, summed over all words of
length `t`. -/
def mass (S : Finset V) (j t : ℕ) : ℕ := ∑ w : Fin t → ι, ∑ y, ends L S w j y

lemma card_bad_le_mass (S : Finset V) (t k : ℕ) : (bad L S t k).card ≤ mass L S k t := by
  rw [bad, Finset.card_filter, mass]
  refine Finset.sum_le_sum fun w _ => ?_
  split_ifs with hw
  · obtain ⟨y, hy⟩ := hw
    exact (Nat.one_le_iff_ne_zero.mpr hy).trans
      (Finset.single_le_sum (f := fun y => ends L S w k y) (fun _ _ => Nat.zero_le _) (mem_univ y))
  · exact Nat.zero_le _

lemma mass_zero_len (S : Finset V) (j : ℕ) : mass L S j 0 = 0 := by
  simp only [mass]
  refine Finset.sum_eq_zero fun w _ => Finset.sum_eq_zero fun y _ => ?_
  cases j <;> simp [ends]

lemma mass_zero_succ (S : Finset V) (t : ℕ) :
    mass L S 0 (t + 1) =
      Fintype.card ι * mass L S 0 t + (touching L S).card * Fintype.card ι ^ t := by
  simp only [mass]
  rw [sum_fun_succ]
  simp_rw [ends_cons_zero, Finset.sum_add_distrib, ite_and, Finset.sum_ite_eq', mem_univ,
    ite_true]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  congr 1
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_fun, Fintype.card_fin]
  rw [← Finset.mul_sum, touching, Finset.card_filter, mul_comm]

lemma mass_succ_succ_le (S : Finset V) {q : ℕ} (hq : ∀ e, (univ.filter (L.Linked e)).card ≤ q)
    (j t : ℕ) :
    mass L S (j + 1) (t + 1) ≤ Fintype.card ι * mass L S (j + 1) t + q * mass L S j t := by
  simp only [mass]
  rw [sum_fun_succ]
  simp_rw [ends_cons_succ, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, ite_true]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  refine Nat.add_le_add_left ?_ _
  rw [Finset.sum_comm]
  calc ∑ v : Fin t → ι, ∑ x, ∑ e, ends L S v j e * (if L.Linked e x then 1 else 0)
      = ∑ v : Fin t → ι, ∑ e, ends L S v j e * (univ.filter (L.Linked e)).card := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [← Finset.mul_sum, Finset.sum_boole]
        rfl
    _ ≤ ∑ v : Fin t → ι, ∑ e, ends L S v j e * q := by
        gcongr with v _ e _; exact hq e
    _ = q * ∑ v : Fin t → ι, ∑ e, ends L S v j e := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun e _ => ?_
        ring

/-- **Chain counting.** If every move is linked to at most `q` moves, the number of linked chains
of `j+1` moves starting at `S` in all words of length `t` is at most
`C(t, j+1) · #touching(S) · q^j · |X|^{t-j-1}`. -/
theorem mass_le (S : Finset V) {q : ℕ} (hq : ∀ e, (univ.filter (L.Linked e)).card ≤ q) :
    ∀ (t j : ℕ), mass L S j t * Fintype.card ι ^ (j + 1) ≤
      t.choose (j + 1) * (touching L S).card * q ^ j * Fintype.card ι ^ t := by
  intro t
  induction t with
  | zero => intro j; simp [mass_zero_len]
  | succ t ih =>
    intro j
    set X := Fintype.card ι
    set N := (touching L S).card
    rcases j with _ | j
    · have h0 := ih 0
      simp only [zero_add, pow_one, pow_zero, mul_one] at h0 ⊢
      rw [mass_zero_succ, Nat.choose_succ_succ, Nat.choose_zero_right]
      calc (X * mass L S 0 t + N * X ^ t) * X = X * (mass L S 0 t * X) + N * X ^ t * X := by ring
        _ ≤ X * (t.choose 1 * N * X ^ t) + N * X ^ t * X := by gcongr
        _ = (1 + t.choose 1) * N * X ^ (t + 1) := by ring
    · have h1 := ih (j + 1)
      have h2 := ih j
      rw [Nat.choose_succ_succ]
      calc mass L S (j + 1) (t + 1) * X ^ (j + 1 + 1)
          ≤ (X * mass L S (j + 1) t + q * mass L S j t) * X ^ (j + 1 + 1) :=
            Nat.mul_le_mul_right _ (mass_succ_succ_le L S hq j t)
        _ = X * (mass L S (j + 1) t * X ^ (j + 1 + 1)) + q * X * (mass L S j t * X ^ (j + 1)) := by
            ring
        _ ≤ X * (t.choose (j + 1 + 1) * N * q ^ (j + 1) * X ^ t) +
              q * X * (t.choose (j + 1) * N * q ^ j * X ^ t) := by gcongr
        _ = (t.choose (j + 1) + t.choose (j + 1 + 1)) * N * q ^ (j + 1) * X ^ (t + 1) := by ring

/-! ### The covariance bound -/

/-- The local part with the chain count inserted:
`|⟪𝒦^t f, (I - 𝒦) g⟫| ≤ ‖f‖ ‖g‖ · N_f N_g q^k · C(t, k+1) / |X|^{k+2}`. -/
theorem local_part_count [Nonempty ι] (h : Projections one P) {Sf Sg : Finset V} {f g : E}
    (hf : f ∈ L.dep Sf) (hg : g ∈ L.dep Sg) (k t : ℕ)
    (hsep : ∀ x, (Sg ∩ L.C x).Nonempty → Disjoint (reach L Sf k) (L.C x))
    {q : ℕ} (hq : ∀ e, (univ.filter (L.Linked e)).card ≤ q) :
    ‖⟪(chain P ^ t) f, g - chain P g⟫_ℂ‖ ≤
      ‖f‖ * ‖g‖ * (touching L Sf).card * (touching L Sg).card * (q : ℝ) ^ k *
        (t.choose (k + 1) : ℝ) / (Fintype.card ι : ℝ) ^ (k + 2) := by
  have hX : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hb : ((bad L Sf t k).card : ℝ) * (Fintype.card ι : ℝ) ^ (k + 1) ≤
      (t.choose (k + 1) : ℝ) * (touching L Sf).card * (q : ℝ) ^ k * (Fintype.card ι : ℝ) ^ t := by
    have := (Nat.mul_le_mul_right _ (card_bad_le_mass L Sf t k)).trans (mass_le L Sf hq t k)
    exact_mod_cast this
  refine (local_part_bound L h hf hg k t hsep).trans ?_
  set A := ‖f‖ * ‖g‖ * ((touching L Sg).card : ℝ)
  have hA : 0 ≤ A := by positivity
  calc A * (bad L Sf t k).card / (Fintype.card ι : ℝ) ^ (t + 1)
      = A * ((bad L Sf t k).card * (Fintype.card ι : ℝ) ^ (k + 1)) /
          ((Fintype.card ι : ℝ) ^ (k + 1) * (Fintype.card ι : ℝ) ^ (t + 1)) := by
        field_simp
    _ ≤ A * ((t.choose (k + 1) : ℝ) * (touching L Sf).card * (q : ℝ) ^ k *
          (Fintype.card ι : ℝ) ^ t) /
          ((Fintype.card ι : ℝ) ^ (k + 1) * (Fintype.card ι : ℝ) ^ (t + 1)) := by
        gcongr
    _ = _ := by
        simp only [A]
        field_simp
        ring

/-- Hockey stick: `Σ_{t<T} C(t, k+1) = C(T, k+2)`. -/
lemma sum_range_choose_succ (k : ℕ) : ∀ T : ℕ,
    ∑ t ∈ range T, t.choose (k + 1) = T.choose (k + 2) := by
  intro T
  induction T with
  | zero => simp
  | succ T ih => rw [sum_range_succ, ih, Nat.choose_succ_succ (n := T) (k := k + 1), add_comm]

variable {w ϖ : ℝ}

/-- **Theorem 64, finite-speed hypothesis discharged.** Under the Poincaré inequality (BP) for the
uniform cube chain, for `f, g` depending on `S_f, S_g` with every move touching `S_g` outside the
`k`-step light cone of `S_f`, and every move linked to at most `q` moves:
`|Cov(f, g)| ≤ e^{-ϖ T / (w |X|)} ‖f - ωf‖ ‖g - ωg‖ + ‖f‖ ‖g‖ N_f N_g q^k C(T, k+2) / |X|^{k+2}`. -/
theorem cov_decay [Nonempty ι] (h : Projections one P) (hw : 0 < w)
    (hP : ∀ f : E, ϖ * var one f ≤ w * dirichlet P f) {Sf Sg : Finset V} {f g : E}
    (hf : f ∈ L.dep Sf) (hg : g ∈ L.dep Sg) (k : ℕ)
    (hsep : ∀ x, (Sg ∩ L.C x).Nonempty → Disjoint (reach L Sf k) (L.C x))
    {q : ℕ} (hq : ∀ e, (univ.filter (L.Linked e)).card ≤ q) (T : ℕ) :
    ‖⟪center one f, center one g⟫_ℂ‖ ≤
      Real.exp (-(ϖ / (w * Fintype.card ι) * T)) * ‖center one f‖ * ‖center one g‖ +
        ‖f‖ * ‖g‖ * (touching L Sf).card * (touching L Sg).card * (q : ℝ) ^ k *
          (T.choose (k + 2) : ℝ) / (Fintype.card ι : ℝ) ^ (k + 2) := by
  refine (cov_bound h hw hP f g T _ fun t _ => local_part_count L h hf hg k t hsep hq).trans ?_
  refine add_le_add le_rfl (le_of_eq ?_)
  rw [← Finset.sum_div, ← Finset.mul_sum]
  congr 2
  exact_mod_cast sum_range_choose_succ k T

/-- **Poisson form.** With `τ = T / |X|` (time in sweeps), the local contribution is at most
`‖f‖ ‖g‖ N_f N_g q^k τ^{k+2} / (k+2)!`, i.e. `(N_f N_g / q²) · (q τ)^m / m!` with `m = k + 2`. -/
theorem cov_decay_poisson [Nonempty ι] (h : Projections one P) (hw : 0 < w)
    (hP : ∀ f : E, ϖ * var one f ≤ w * dirichlet P f) {Sf Sg : Finset V} {f g : E}
    (hf : f ∈ L.dep Sf) (hg : g ∈ L.dep Sg) (k : ℕ)
    (hsep : ∀ x, (Sg ∩ L.C x).Nonempty → Disjoint (reach L Sf k) (L.C x))
    {q : ℕ} (hq : ∀ e, (univ.filter (L.Linked e)).card ≤ q) (T : ℕ) :
    ‖⟪center one f, center one g⟫_ℂ‖ ≤
      Real.exp (-(ϖ / (w * Fintype.card ι) * T)) * ‖center one f‖ * ‖center one g‖ +
        ‖f‖ * ‖g‖ * (touching L Sf).card * (touching L Sg).card * (q : ℝ) ^ k *
          (((T : ℝ) / Fintype.card ι) ^ (k + 2) / ((k + 2).factorial : ℝ)) := by
  refine (cov_decay L h hw hP hf hg k hsep hq T).trans (add_le_add le_rfl ?_)
  have hX : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hc := Nat.choose_le_pow_div (α := ℝ) (k + 2) T
  rw [mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ((T.choose (k + 2) : ℕ) : ℝ) / (Fintype.card ι : ℝ) ^ (k + 2)
      ≤ ((T : ℝ) ^ (k + 2) / ((k + 2).factorial : ℝ)) / (Fintype.card ι : ℝ) ^ (k + 2) :=
        div_le_div_of_nonneg_right (by simpa using hc) (by positivity)
    _ = _ := by rw [div_pow]; ring

/-- **Exponential decay in the light-cone distance.** Choosing `T = ⌊m |X| / (e² q)⌋`, `m = k + 2`:
`|Cov(f, g)| ≤ e^{ϖ/(w|X|)} e^{-ϖ m / (w e² q)} ‖f - ωf‖ ‖g - ωg‖ + (N_f N_g / q²) e^{-m} ‖f‖ ‖g‖`.
The only hypotheses on the dynamics are the Poincaré inequality `hP` (BP), the projection
structure and the locality of the moves. -/
theorem cov_decay_exp [Nonempty ι] (h : Projections one P) (hw : 0 < w) (hϖ : 0 ≤ ϖ)
    (hP : ∀ f : E, ϖ * var one f ≤ w * dirichlet P f) {Sf Sg : Finset V} {f g : E}
    (hf : f ∈ L.dep Sf) (hg : g ∈ L.dep Sg) (k : ℕ)
    (hsep : ∀ x, (Sg ∩ L.C x).Nonempty → Disjoint (reach L Sf k) (L.C x))
    {q : ℕ} (hq : ∀ e, (univ.filter (L.Linked e)).card ≤ q) (hq1 : 1 ≤ q) :
    ‖⟪center one f, center one g⟫_ℂ‖ ≤
      Real.exp (ϖ / (w * Fintype.card ι)) * Real.exp (-(ϖ * (k + 2) / (w * Real.exp 2 * q))) *
          ‖center one f‖ * ‖center one g‖ +
        ‖f‖ * ‖g‖ * (touching L Sf).card * (touching L Sg).card / (q : ℝ) ^ 2 *
          Real.exp (-(k + 2 : ℝ)) := by
  have hX : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  set X : ℝ := (Fintype.card ι : ℝ)
  set m : ℕ := k + 2
  set a : ℝ := m * X / (Real.exp 2 * q)
  have ha : 0 ≤ a := by positivity
  set T : ℕ := ⌊a⌋₊
  have hT1 : (T : ℝ) ≤ a := Nat.floor_le ha
  have hT2 : a - 1 < T := Nat.sub_one_lt_floor a
  refine (cov_decay_poisson L h hw hP hf hg k hsep hq T).trans (add_le_add ?_ ?_)
  · -- the relaxation term
    rw [← Real.exp_add]
    gcongr
    have hc : 0 ≤ ϖ / (w * X) := by positivity
    have : ϖ / (w * X) * (a - 1) ≤ ϖ / (w * X) * T := mul_le_mul_of_nonneg_left hT2.le hc
    have hid : ϖ / (w * X) * a = ϖ * (k + 2) / (w * Real.exp 2 * q) := by
      simp only [a, m]; push_cast; field_simp
    nlinarith
  · -- the chain term
    have hz : (0 : ℝ) ≤ T / X := by positivity
    have hm : 0 < m := by omega
    have hzm : Real.exp 1 * (T / X) / m ≤ (Real.exp 1 * q)⁻¹ := by
      have hm' : (0 : ℝ) < m := by exact_mod_cast hm
      rw [div_le_iff₀ hm', le_inv_mul_iff₀ (by positivity)]
      calc Real.exp 1 * q * (Real.exp 1 * (T / X)) = Real.exp 2 * q * T / X := by
            rw [he2]; ring
        _ ≤ Real.exp 2 * q * a / X := by gcongr
        _ = m := by simp only [a]; field_simp
    have h1 := pow_div_factorial_le hz hm
    have h2 : (Real.exp 1 * (T / X) / m) ^ m ≤ ((Real.exp 1 * q)⁻¹) ^ m :=
      pow_le_pow_left₀ (by positivity) hzm m
    have h3 : (q : ℝ) ^ k * ((Real.exp 1 * q)⁻¹) ^ m = Real.exp (-(k + 2 : ℝ)) / (q : ℝ) ^ 2 := by
      have hek : Real.exp ((k : ℝ) + 2) = Real.exp 1 ^ (k + 2) := by
        rw [← Real.exp_nat_mul]; push_cast; ring_nf
      simp only [m]
      rw [Real.exp_neg, inv_pow, hek, mul_pow]
      field_simp
      ring
    calc ‖f‖ * ‖g‖ * (touching L Sf).card * (touching L Sg).card * (q : ℝ) ^ k *
          (((T : ℝ) / X) ^ m / (m.factorial : ℝ))
        ≤ ‖f‖ * ‖g‖ * (touching L Sf).card * (touching L Sg).card *
            ((q : ℝ) ^ k * ((Real.exp 1 * q)⁻¹) ^ m) := by
          rw [mul_assoc _ ((q : ℝ) ^ k)]
          gcongr
          exact h1.trans h2
      _ = _ := by rw [h3]; ring

end Abstract

/-! ## The torus geometry: cubes `x + [0, n)^d` on `(ℤ/Lℤ)^d` -/

section Torus

variable (d M : ℕ) [NeZero M]

/-- Sites of the torus `(ℤ/Mℤ)^d`. -/
abbrev Site := Fin d → ZMod M

variable {d M}

/-- The cube `x + [0, n)^d` (the coordinates changed by the move at `x`). -/
def cube (n : ℕ) (x : Site d M) : Finset (Site d M) :=
  univ.image fun a : Fin d → Fin n => fun i => x i + ((a i : ℕ) : ZMod M)

/-- The read region `x + [-1, n]^d` (the move at `x` reads the cube and its boundary layer). -/
def reads (n : ℕ) (x : Site d M) : Finset (Site d M) :=
  univ.image fun a : Fin d → Fin (n + 2) => fun i => x i + ((a i : ℕ) : ZMod M) - 1

/-- If the read region of `x` meets the cube of `y`, then `y - x ∈ [-n, n]^d`. -/
lemma linked_offset {n : ℕ} {x y : Site d M} (h : (reads n x ∩ cube n y).Nonempty) :
    ∃ c : Fin d → Fin (2 * n + 1), y = fun i => x i + ((c i : ℕ) : ZMod M) - n := by
  obtain ⟨v, hv⟩ := h
  rw [mem_inter] at hv
  obtain ⟨a, -, ha⟩ := mem_image.mp hv.1
  obtain ⟨b, -, hb⟩ := mem_image.mp hv.2
  refine ⟨fun i => ⟨a i + (n - 1 - b i), by have := (a i).2; have := (b i).2; omega⟩, ?_⟩
  funext i
  have hab := congrFun (ha.trans hb.symm) i
  have hbi : (b i : ℕ) + 1 ≤ n := (b i).2
  simp only
  rw [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  linear_combination -hab

/-- **The link count.** At most `(2n+1)^d` cubes are linked to a given one; for `d = 4` this is
`q_n n^4` with `q_n = (2 + 1/n)^4`. -/
theorem card_linked_le_cube (n : ℕ) (x : Site d M) :
    (univ.filter fun y => (reads n x ∩ cube n y).Nonempty).card ≤ (2 * n + 1) ^ d := by
  calc (univ.filter fun y => (reads n x ∩ cube n y).Nonempty).card
      ≤ (univ.image fun c : Fin d → Fin (2 * n + 1) =>
          fun i => x i + ((c i : ℕ) : ZMod M) - n).card := by
        apply card_le_card
        intro y hy
        obtain ⟨c, hc⟩ := linked_offset (mem_filter.mp hy).2
        exact mem_image.mpr ⟨c, mem_univ _, hc.symm⟩
    _ ≤ (univ : Finset (Fin d → Fin (2 * n + 1))).card := card_image_le
    _ = (2 * n + 1) ^ d := by simp

theorem two_mul_add_one_pow_four (n : ℕ) (hn : 0 < n) :
    (((2 * n + 1) ^ 4 : ℕ) : ℝ) = qn n * (n : ℝ) ^ 4 := by
  have : (0 : ℝ) < n := by exact_mod_cast hn
  rw [qn, ← mul_pow]
  push_cast
  congr 1
  field_simp

/-- Integer offsets between a cube point and a read point of the same move. -/
lemma reads_offset {n : ℕ} {x u v : Site d M} (hu : u ∈ cube n x) (hv : v ∈ reads n x) :
    ∃ c : Fin d → ℤ, (∀ i, |c i| ≤ n) ∧ v = u + fun i => ((c i : ℤ) : ZMod M) := by
  obtain ⟨b, -, rfl⟩ := mem_image.mp hu
  obtain ⟨a, -, rfl⟩ := mem_image.mp hv
  refine ⟨fun i => (a i : ℤ) - 1 - (b i : ℤ), fun i => ?_, ?_⟩
  · have := (a i).2; have := (b i).2
    show |((a i : ℕ) : ℤ) - 1 - ((b i : ℕ) : ℤ)| ≤ (n : ℤ)
    rw [abs_le]; constructor <;> omega
  · funext i; simp only [Pi.add_apply]; push_cast; ring

lemma cube_offset {n : ℕ} {x u v : Site d M} (hu : u ∈ cube n x) (hv : v ∈ cube n x) :
    ∃ c : Fin d → ℤ, (∀ i, |c i| ≤ n) ∧ v = u + fun i => ((c i : ℤ) : ZMod M) := by
  obtain ⟨b, -, rfl⟩ := mem_image.mp hu
  obtain ⟨a, -, rfl⟩ := mem_image.mp hv
  refine ⟨fun i => (a i : ℤ) - (b i : ℤ), fun i => ?_, ?_⟩
  · have := (a i).2; have := (b i).2
    show |((a i : ℕ) : ℤ) - ((b i : ℕ) : ℤ)| ≤ (n : ℤ)
    rw [abs_le]; constructor <;> omega
  · funext i; simp only [Pi.add_apply]; push_cast; ring

/-- `Sf` and `Sg` are at torus sup-distance `> r`. -/
def FarApart {κ : Type*} (Sf Sg : Finset (Site d M × κ)) (r : ℕ) : Prop :=
  ∀ s ∈ Sf, ∀ s' ∈ Sg, ∀ c : Fin d → ℤ, (∀ i, |c i| ≤ r) →
    s'.1 ≠ s.1 + fun i => ((c i : ℤ) : ZMod M)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
variable {P : Site d M → E →L[ℂ] E} (L : Locality (V := Site d M × κ) P)

/-- The hypothesis that `L` has the torus cube geometry (coordinates `Site × κ`, e.g. `κ = Fin d`
link directions). -/
structure TorusGeom (n : ℕ) : Prop where
  hC : ∀ x, L.C x = cube n x ×ˢ univ
  hR : ∀ x, L.R x = reads n x ×ˢ univ

variable {L}

theorem TorusGeom.card_linked_le {n : ℕ} (hT : TorusGeom L n) (e : Site d M) :
    (univ.filter (L.Linked e)).card ≤ (2 * n + 1) ^ d := by
  refine le_trans (card_le_card ?_) (card_linked_le_cube (M := M) n e)
  intro y hy
  obtain ⟨v, hv⟩ := (mem_filter.mp hy).2
  rw [hT.hC, hT.hR, mem_inter, mem_product, mem_product] at hv
  exact mem_filter.mpr ⟨mem_univ _, v.1, mem_inter.mpr ⟨hv.1.1, hv.2.1⟩⟩

/-- **Light cone on the torus.** `reach S j ⊆ S + [-jn, jn]^d`. -/
theorem TorusGeom.reach_offset {n : ℕ} (hT : TorusGeom L n) (S : Finset (Site d M × κ)) :
    ∀ (j : ℕ) (v : Site d M × κ), v ∈ reach L S j →
      ∃ s ∈ S, ∃ c : Fin d → ℤ, (∀ i, |c i| ≤ j * n) ∧ v.1 = s.1 + fun i => ((c i : ℤ) : ZMod M) := by
  intro j
  induction j with
  | zero =>
    intro v hv
    exact ⟨v, hv, 0, fun i => by simp, by funext i; simp⟩
  | succ j ih =>
    intro v hv
    simp only [reach, mem_union, mem_biUnion, mem_filter, mem_univ, true_and] at hv
    rcases hv with hv | ⟨x, ⟨u, hu⟩, hvR⟩
    · obtain ⟨s, hs, c, hc, hcv⟩ := ih v hv
      exact ⟨s, hs, c, fun i => (hc i).trans (by push_cast; nlinarith [Int.natCast_nonneg n]), hcv⟩
    · rw [mem_inter] at hu
      rw [hT.hC, mem_product] at hu
      rw [hT.hR, mem_product] at hvR
      obtain ⟨s, hs, c, hc, hcu⟩ := ih u hu.1
      obtain ⟨c', hc', hcv⟩ := reads_offset hu.2.1 hvR.1
      refine ⟨s, hs, c + c', fun i => ?_, ?_⟩
      · simp only [Pi.add_apply]
        calc |c i + c' i| ≤ |c i| + |c' i| := abs_add_le _ _
          _ ≤ j * n + n := add_le_add (hc i) (hc' i)
          _ = ((j + 1 : ℕ) : ℤ) * n := by push_cast; ring
      · rw [hcv, hcu]; funext i; simp only [Pi.add_apply]; push_cast; ring

/-- Supports at torus sup-distance `> (k+1) n` satisfy the separation hypothesis. -/
theorem TorusGeom.sep_of_farApart {n : ℕ} (hT : TorusGeom L n) {Sf Sg : Finset (Site d M × κ)}
    (k : ℕ) (hfar : FarApart Sf Sg ((k + 1) * n)) :
    ∀ x, (Sg ∩ L.C x).Nonempty → Disjoint (reach L Sf k) (L.C x) := by
  intro x ⟨s', hs'⟩ 
  rw [Finset.disjoint_left]
  intro v hv hvC
  rw [mem_inter, hT.hC, mem_product] at hs'
  rw [hT.hC, mem_product] at hvC
  obtain ⟨s, hs, c, hc, hcv⟩ := hT.reach_offset Sf k v hv
  obtain ⟨c', hc', hcs⟩ := cube_offset hvC.1 hs'.2.1
  refine hfar s hs s' hs'.1 (c + c') (fun i => ?_) ?_
  · simp only [Pi.add_apply]
    calc |c i + c' i| ≤ |c i| + |c' i| := abs_add_le _ _
      _ ≤ k * n + n := add_le_add (hc i) (hc' i)
      _ = (((k + 1) * n : ℕ) : ℤ) := by push_cast; ring
  · rw [hcs, hcv]; funext i; simp only [Pi.add_apply]; push_cast; ring

variable {one : E} {w ϖ : ℝ}

/-- **Covariance decay on the torus `(ℤ/Mℤ)^d`.** Cube moves `x + [0, n)^d` reading
`x + [-1, n]^d`, supports at sup-distance `> (k+1) n`: under BP (`hP`),
`|Cov(f, g)| ≤ e^{ϖ/(w|X|)} e^{-ϖ (k+2) / (w e² (2n+1)^d)} ‖f - ωf‖ ‖g - ωg‖
  + N_f N_g (2n+1)^{-2d} e^{-(k+2)} ‖f‖ ‖g‖`. -/
theorem TorusGeom.cov_decay {n : ℕ} (hT : TorusGeom L n)
    (h : Projections one P) (hw : 0 < w) (hϖ : 0 ≤ ϖ)
    (hP : ∀ f : E, ϖ * var one f ≤ w * dirichlet P f) {Sf Sg : Finset (Site d M × κ)} {f g : E}
    (hf : f ∈ L.dep Sf) (hg : g ∈ L.dep Sg) (k : ℕ) (hfar : FarApart Sf Sg ((k + 1) * n)) :
    ‖⟪center one f, center one g⟫_ℂ‖ ≤
      Real.exp (ϖ / (w * Fintype.card (Site d M))) *
          Real.exp (-(ϖ * (k + 2) / (w * Real.exp 2 * (((2 * n + 1) ^ d : ℕ) : ℝ)))) *
          ‖center one f‖ * ‖center one g‖ +
        ‖f‖ * ‖g‖ * (touching L Sf).card * (touching L Sg).card /
          (((2 * n + 1) ^ d : ℕ) : ℝ) ^ 2 * Real.exp (-(k + 2 : ℝ)) :=
  cov_decay_exp L h hw hϖ hP hf hg k (hT.sep_of_farApart k hfar) hT.card_linked_le
    (Nat.one_le_iff_ne_zero.mpr (by positivity))

end Torus

/-- **Covariance decay on the 4D torus**, with `q_n n⁴ = (2n+1)⁴`, `q_n = (2 + 1/n)^4`:
`|Cov(f, g)| ≤ e^{ϖ/(w|X|)} e^{-ϖ (k+2) / (w e² q_n n⁴)} ‖f - ωf‖ ‖g - ωg‖
  + N_f N_g (q_n n⁴)⁻² e^{-(k+2)} ‖f‖ ‖g‖`. -/
theorem cov_decay_torus4 {M : ℕ} [NeZero M]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {κ : Type*} [Fintype κ] [DecidableEq κ] {P : Site 4 M → E →L[ℂ] E}
    {L : Locality (V := Site 4 M × κ) P} {one : E} {w ϖ : ℝ}
    {n : ℕ} (hn : 0 < n) (hT : TorusGeom L n)
    (h : Projections one P) (hw : 0 < w) (hϖ : 0 ≤ ϖ)
    (hP : ∀ f : E, ϖ * var one f ≤ w * dirichlet P f) {Sf Sg : Finset (Site 4 M × κ)} {f g : E}
    (hf : f ∈ L.dep Sf) (hg : g ∈ L.dep Sg) (k : ℕ) (hfar : FarApart Sf Sg ((k + 1) * n)) :
    ‖⟪center one f, center one g⟫_ℂ‖ ≤
      Real.exp (ϖ / (w * Fintype.card (Site 4 M))) *
          Real.exp (-(ϖ * (k + 2) / (w * Real.exp 2 * (qn n * (n : ℝ) ^ 4)))) *
          ‖center one f‖ * ‖center one g‖ +
        ‖f‖ * ‖g‖ * (touching L Sf).card * (touching L Sg).card / (qn n * (n : ℝ) ^ 4) ^ 2 *
          Real.exp (-(k + 2 : ℝ)) := by
  have := hT.cov_decay h hw hϖ hP hf hg k hfar
  rwa [two_mul_add_one_pow_four n hn] at this


/-! ## A concrete instance: heat-bath (Gibbs conditional expectation) moves -/

section Gibbs

variable {V : Type*} [Fintype V] [DecidableEq V] {A : Type*} [Fintype A] [DecidableEq A]

/-- The Hilbert space `ℓ²(A^V)`; a function `φ` in `L²(μ)` is represented by `√μ · φ`. -/
abbrev GE (V A : Type*) [Fintype V] [Fintype A] := EuclideanSpace ℂ (V → A)

/-- The operator with a real kernel `K`. -/
noncomputable def kerOp (K : (V → A) → (V → A) → ℝ) : GE V A →L[ℂ] GE V A :=
  LinearMap.toContinuousLinearMap
  { toFun := fun u => WithLp.toLp 2 (fun σ => ∑ τ, (K σ τ : ℂ) * u τ)
    map_add' := by
      intro u v; ext σ; simp [mul_add, Finset.sum_add_distrib]
    map_smul' := by
      intro c u; ext σ; simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => ?_; ring }

lemma kerOp_apply (K : (V → A) → (V → A) → ℝ) (u : GE V A) (σ : V → A) :
    kerOp K u σ = ∑ τ, (K σ τ : ℂ) * u τ := rfl

lemma inner_GE (u v : GE V A) : ⟪u, v⟫_ℂ = ∑ σ, (starRingEnd ℂ) (u σ) * v σ := by
  rw [PiLp.inner_apply]; simp [mul_comm]

lemma kerOp_symm (K : (V → A) → (V → A) → ℝ) (hK : ∀ σ τ, K σ τ = K τ σ) :
    ((kerOp K : GE V A →L[ℂ] GE V A) : GE V A →ₗ[ℂ] GE V A).IsSymmetric := by
  intro u v
  simp only [ContinuousLinearMap.coe_coe, inner_GE, kerOp_apply, map_sum, map_mul,
    Complex.conj_ofReal, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ _ => ?_
  rw [hK]; ring

lemma kerOp_idem (K : (V → A) → (V → A) → ℝ) (hK : ∀ σ ρ, ∑ τ, K σ τ * K τ ρ = K σ ρ)
    (u : GE V A) : kerOp K (kerOp K u) = kerOp K u := by
  ext σ
  simp only [kerOp_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [← hK σ ρ, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun τ _ => ?_
  push_cast; ring

/-! ### Conditional expectations of a positive weight -/

/-- `σ` and `τ` agree off `C`. -/
def Agree (C : Finset V) (σ τ : V → A) : Prop := ∀ v, v ∉ C → σ v = τ v

instance (C : Finset V) (σ τ : V → A) : Decidable (Agree C σ τ) := by
  unfold Agree; infer_instance

lemma Agree.symm {C : Finset V} {σ τ : V → A} (h : Agree C σ τ) : Agree C τ σ :=
  fun v hv => (h v hv).symm

lemma Agree.trans {C : Finset V} {σ τ ρ : V → A} (h : Agree C σ τ) (h' : Agree C τ ρ) :
    Agree C σ ρ := fun v hv => (h v hv).trans (h' v hv)

variable (μ : (V → A) → ℝ)

/-- The conditional partition function `Z_C(σ) = Σ_{τ = σ off C} μ τ`. -/
def Zc (C : Finset V) (σ : V → A) : ℝ := ∑ τ, if Agree C σ τ then μ τ else 0

lemma Zc_congr {C : Finset V} {σ σ' : V → A} (h : Agree C σ σ') : Zc μ C σ = Zc μ C σ' := by
  refine Finset.sum_congr rfl fun τ _ => ?_
  by_cases h1 : Agree C σ τ
  · rw [ite_eq_left h1, ite_eq_left (h.symm.trans h1)]
  · rw [ite_eq_right h1, ite_eq_right fun h2 => h1 (h.trans h2)]

variable {μ}

lemma Zc_pos (hμ : ∀ σ, 0 < μ σ) (C : Finset V) (σ : V → A) : 0 < Zc μ C σ := by
  unfold Zc
  refine lt_of_lt_of_le (hμ σ) ?_
  have := Finset.single_le_sum (f := fun τ => if Agree C σ τ then μ τ else 0)
    (fun τ _ => by split_ifs <;> [exact (hμ τ).le; exact le_rfl]) (mem_univ σ)
  simpa [show Agree C σ σ from fun _ _ => rfl] using this

variable (μ)

/-- The symmetrized heat-bath kernel `√μ(σ) √μ(τ) / Z_C(σ)` on `{τ = σ off C}`. -/
noncomputable def gker (C : Finset V) (σ τ : V → A) : ℝ :=
  if Agree C σ τ then Real.sqrt (μ σ) * Real.sqrt (μ τ) / Zc μ C σ else 0

variable {μ}

lemma gker_symm (C : Finset V) (σ τ : V → A) : gker μ C σ τ = gker μ C τ σ := by
  unfold gker
  by_cases h : Agree C σ τ
  · rw [ite_eq_left h, ite_eq_left h.symm, Zc_congr μ h]; ring
  · rw [ite_eq_right h, ite_eq_right fun h' => h h'.symm]

lemma gker_mul (hμ : ∀ σ, 0 < μ σ) (C : Finset V) (σ τ ρ : V → A) :
    gker μ C σ τ * gker μ C τ ρ = (if Agree C σ τ then μ τ else 0) *
      (if Agree C σ ρ then Real.sqrt (μ σ) * Real.sqrt (μ ρ) / Zc μ C σ ^ 2 else 0) := by
  unfold gker
  by_cases h1 : Agree C σ τ
  · by_cases h2 : Agree C σ ρ
    · rw [ite_eq_left h1, ite_eq_left (h1.symm.trans h2), ite_eq_left h1, ite_eq_left h2, ← Zc_congr μ h1]
      have hZ := (Zc_pos hμ C σ).ne'
      have hs := Real.mul_self_sqrt (hμ τ).le
      field_simp
      linear_combination (Real.sqrt (μ σ) * Real.sqrt (μ ρ)) * hs
    · rw [ite_eq_left h1, ite_eq_right fun h3 => h2 (h1.trans h3), ite_eq_right h2]; ring
  · rw [ite_eq_right h1, ite_eq_right h1]; ring

lemma gker_idem (hμ : ∀ σ, 0 < μ σ) (C : Finset V) (σ ρ : V → A) :
    ∑ τ, gker μ C σ τ * gker μ C τ ρ = gker μ C σ ρ := by
  simp_rw [gker_mul hμ]
  rw [← Finset.sum_mul]
  change Zc μ C σ * _ = _
  unfold gker
  have hZ := (Zc_pos hμ C σ).ne'
  split_ifs
  · field_simp
  · ring

/-- The normalized ground state `√(μ / Σμ)`. -/
noncomputable def gone (μ : (V → A) → ℝ) : GE V A :=
  WithLp.toLp 2 (fun σ => (Real.sqrt (μ σ / ∑ τ, μ τ) : ℂ))

lemma gone_apply (σ : V → A) : gone μ σ = (Real.sqrt (μ σ / ∑ τ, μ τ) : ℂ) := rfl

lemma norm_gone (hμ : ∀ σ, 0 < μ σ) [Nonempty (V → A)] : ‖gone μ‖ = 1 := by
  have hS : 0 < ∑ τ, μ τ := Finset.sum_pos (fun τ _ => hμ τ) univ_nonempty
  rw [EuclideanSpace.norm_eq]
  simp only [gone_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [← Real.sqrt_one]
  congr 1
  rw [Finset.sum_congr rfl fun σ _ => Real.sq_sqrt (div_nonneg (hμ σ).le hS.le), ← Finset.sum_div,
    div_self hS.ne']

lemma gker_fix [Nonempty (V → A)] (hμ : ∀ σ, 0 < μ σ) (C : Finset V) (σ : V → A) :
    ∑ τ, gker μ C σ τ * Real.sqrt (μ τ / ∑ ρ, μ ρ) = Real.sqrt (μ σ / ∑ ρ, μ ρ) := by
  have hZ := (Zc_pos hμ C σ).ne'
  have hS : 0 < ∑ τ, μ τ := Finset.sum_pos (fun τ _ => hμ τ) univ_nonempty
  have hsq : Real.sqrt (∑ τ, μ τ) ≠ 0 := (Real.sqrt_pos.mpr hS).ne'
  have h1 : ∀ τ, gker μ C σ τ * Real.sqrt (μ τ / ∑ ρ, μ ρ) = (if Agree C σ τ then μ τ else 0) *
      (Real.sqrt (μ σ) / (Zc μ C σ * Real.sqrt (∑ ρ, μ ρ))) := by
    intro τ
    unfold gker
    split_ifs
    · rw [Real.sqrt_div' _ hS.le]
      have hs := Real.mul_self_sqrt (hμ τ).le
      field_simp
      linear_combination Real.sqrt (μ σ) * hs
    · ring
  simp_rw [h1]
  rw [← Finset.sum_mul]
  change Zc μ C σ * _ = _
  rw [Real.sqrt_div' _ hS.le]
  field_simp

/-- **Heat-bath moves are orthogonal projections fixing the ground state.** -/
theorem gibbs_projections [Nonempty (V → A)] {ι : Type*} (hμ : ∀ σ, 0 < μ σ) (C : ι → Finset V) :
    Projections (gone μ) (fun x => kerOp (gker μ (C x))) where
  norm_one := norm_gone hμ
  symm x := kerOp_symm _ (gker_symm (C x))
  idem x u := kerOp_idem _ (gker_idem hμ (C x)) u
  fix x := by
    ext σ
    rw [kerOp_apply, gone_apply, ← gker_fix hμ (C x) σ, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [gone_apply]; push_cast; ring

/-! ### Locality of the heat-bath moves -/

/-- Replace the coordinates of `σ'` in `C` by those of `τ`. -/
def glue (C : Finset V) (τ σ' : V → A) : V → A := fun v => if v ∈ C then τ v else σ' v

lemma sum_agree_transfer {M : Type*} [AddCommMonoid M] (C : Finset V) (σ σ' : V → A)
    (G G' : (V → A) → M) (h : ∀ τ, Agree C σ τ → G τ = G' (glue C τ σ')) :
    ∑ τ, (if Agree C σ τ then G τ else 0) = ∑ τ, (if Agree C σ' τ then G' τ else 0) := by
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun τ => glue C τ σ') (fun τ => glue C τ σ) ?_ ?_ ?_ ?_ ?_
  · intro τ _; simp only [mem_filter, mem_univ, true_and]
    intro v hv; simp [glue, hv]
  · intro τ _; simp only [mem_filter, mem_univ, true_and]
    intro v hv; simp [glue, hv]
  · intro τ hτ
    simp only [mem_filter, mem_univ, true_and] at hτ
    funext v; by_cases hv : v ∈ C
    · simp [glue, hv]
    · simp [glue, hv, hτ v hv]
  · intro τ hτ
    simp only [mem_filter, mem_univ, true_and] at hτ
    funext v; by_cases hv : v ∈ C
    · simp [glue, hv]
    · simp [glue, hv, hτ v hv]
  · intro τ hτ
    simp only [mem_filter, mem_univ, true_and] at hτ
    exact h τ hτ

/-- `F u = u / √μ`, the `L²(μ)` function represented by `u`. -/
noncomputable def dens (μ : (V → A) → ℝ) (u : GE V A) (σ : V → A) : ℂ :=
  u σ / (Real.sqrt (μ σ) : ℂ)

lemma sqrt_ne (hμ : ∀ σ, 0 < μ σ) (σ : V → A) : ((Real.sqrt (μ σ) : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_pos.mpr (hμ σ)).ne'

lemma dens_kerOp (hμ : ∀ σ, 0 < μ σ) (C : Finset V) (u : GE V A) (σ : V → A) :
    dens μ (kerOp (gker μ C) u) σ =
      ∑ τ, (if Agree C σ τ then ((μ τ / Zc μ C σ : ℝ) : ℂ) * dens μ u τ else 0) := by
  rw [dens, kerOp_apply, Finset.sum_div]
  refine Finset.sum_congr rfl fun τ _ => ?_
  unfold gker
  split_ifs
  · have h1 := sqrt_ne hμ σ
    have h2 := sqrt_ne hμ τ
    have hZ : ((Zc μ C σ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Zc_pos hμ C σ).ne'
    have hs : ((Real.sqrt (μ τ) : ℝ) : ℂ) * (Real.sqrt (μ τ) : ℝ) = (μ τ : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (hμ τ).le
    rw [dens]
    push_cast
    field_simp
    linear_combination (u τ) * hs
  · simp

/-- A positive weight with a local factorization for each move: `μ = a_x b_x` with `a_x`
independent of the coordinates in `C x` and `b_x` depending only on those in `R x`
(true for any product of local factors when `R x` contains every factor meeting `C x`). -/
structure LocalSpec (μ : (V → A) → ℝ) (ι : Type*) where
  C : ι → Finset V
  R : ι → Finset V
  a : ι → (V → A) → ℝ
  b : ι → (V → A) → ℝ
  fac : ∀ x σ, μ σ = a x σ * b x σ
  a_loc : ∀ x σ τ, Agree (C x) σ τ → a x σ = a x τ
  b_loc : ∀ x (σ τ : V → A), (∀ v ∈ R x, σ v = τ v) → b x σ = b x τ

/-- Vectors representing functions of the coordinates in `W`. -/
noncomputable def depG (μ : (V → A) → ℝ) (W : Finset V) : Submodule ℂ (GE V A) where
  carrier := {u | ∀ σ σ' : V → A, (∀ v ∈ W, σ v = σ' v) → dens μ u σ = dens μ u σ'}
  add_mem' := by
    intro u v hu hv σ σ' h
    simp only [dens, PiLp.add_apply, add_div] at hu hv ⊢
    rw [hu σ σ' h, hv σ σ' h]
  zero_mem' := by intro σ σ' _; simp [dens]
  smul_mem' := by
    intro c u hu σ σ' h
    simp only [dens, PiLp.smul_apply, smul_eq_mul, mul_div_assoc] at hu ⊢
    rw [hu σ σ' h]

/-- **The heat-bath moves of a local specification form a `Locality`.** -/
noncomputable def gibbsLocality {ι : Type*} (hμ : ∀ σ, 0 < μ σ) (G : LocalSpec μ ι) :
    Locality (V := V) (fun x => kerOp (gker μ (G.C x))) where
  dep := depG μ
  mono := by
    intro W W' hWW' u hu σ σ' h
    exact hu σ σ' fun v hv => h v (hWW' hv)
  C := G.C
  R := G.R
  fixes := by
    intro W u x hu hdis
    have hF : ∀ τ σ, Agree (G.C x) σ τ → dens μ u τ = dens μ u σ := fun τ σ h =>
      (hu σ τ fun v hv => h v (Finset.disjoint_left.mp hdis hv)).symm
    ext σ
    have key := dens_kerOp hμ (G.C x) u σ
    have hsum : ∑ τ, (if Agree (G.C x) σ τ then ((μ τ / Zc μ (G.C x) σ : ℝ) : ℂ) * dens μ u τ
        else 0) = dens μ u σ := by
      have : ∀ τ, (if Agree (G.C x) σ τ then ((μ τ / Zc μ (G.C x) σ : ℝ) : ℂ) * dens μ u τ else 0)
          = ((if Agree (G.C x) σ τ then μ τ else 0 : ℝ) : ℂ) *
              (dens μ u σ / ((Zc μ (G.C x) σ : ℝ) : ℂ)) := by
        intro τ; split_ifs with h
        · rw [hF τ σ h]; push_cast; ring
        · simp
      simp_rw [this]
      rw [← Finset.sum_mul, ← Complex.ofReal_sum]
      change ((Zc μ (G.C x) σ : ℝ) : ℂ) * _ = _
      have hZ : ((Zc μ (G.C x) σ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Zc_pos hμ _ σ).ne'
      field_simp
    rw [← key] at hsum
    have h1 := sqrt_ne hμ σ
    unfold dens at hsum
    field_simp at hsum
    exact hsum
  moves := by
    intro W u x hu σ σ' h
    -- rewrite through the factor `b`
    have hB : ∀ ρ : V → A, ∀ τ, Agree (G.C x) ρ τ →
        μ τ / Zc μ (G.C x) ρ = G.b x τ /
          ∑ τ', (if Agree (G.C x) ρ τ' then G.b x τ' else 0) := by
      intro ρ τ hτ
      have hZ : Zc μ (G.C x) ρ = G.a x ρ * ∑ τ', (if Agree (G.C x) ρ τ' then G.b x τ' else 0) := by
        unfold Zc; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ' _ => ?_
        split_ifs with h'
        · rw [G.fac x τ', G.a_loc x ρ τ' h']
        · ring
      have ha : G.a x ρ ≠ 0 := by
        intro h0; have := G.fac x ρ; rw [h0, zero_mul] at this; exact (hμ ρ).ne' this
      rw [hZ, G.fac x τ, ← G.a_loc x ρ τ hτ, mul_div_mul_left _ _ ha]
    have hform : ∀ ρ : V → A, dens μ (kerOp (gker μ (G.C x)) u) ρ =
        (∑ τ, (if Agree (G.C x) ρ τ then ((G.b x τ : ℝ) : ℂ) * dens μ u τ else 0)) /
          ((∑ τ', (if Agree (G.C x) ρ τ' then G.b x τ' else 0) : ℝ) : ℂ) := by
      intro ρ
      rw [dens_kerOp hμ, Finset.sum_div]
      refine Finset.sum_congr rfl fun τ _ => ?_
      split_ifs with hτ
      · rw [hB ρ τ hτ]; push_cast; ring
      · simp
    have hglue : ∀ τ, Agree (G.C x) σ τ → ∀ v ∈ W ∪ G.R x, τ v = glue (G.C x) τ σ' v := by
      intro τ hτ v hv
      by_cases hvC : v ∈ G.C x
      · simp [glue, hvC]
      · simp only [glue, hvC, ite_false]; rw [← hτ v hvC]; exact h v hv
    change dens μ _ σ = dens μ _ σ'
    rw [hform σ, hform σ']
    congr 1
    · refine sum_agree_transfer (G.C x) σ σ' _ _ fun τ hτ => ?_
      rw [G.b_loc x τ (glue (G.C x) τ σ') fun v hv => hglue τ hτ v (mem_union_right _ hv),
        hu τ (glue (G.C x) τ σ') fun v hv => hglue τ hτ v (mem_union_left _ hv)]
    · congr 1
      refine sum_agree_transfer (G.C x) σ σ' _ _ fun τ hτ => ?_
      exact G.b_loc x τ (glue (G.C x) τ σ') fun v hv => hglue τ hτ v (mem_union_right _ hv)

/-- **Products of local factors.** `μ = Π_F φ_F` with `φ_F` depending only on `supp F`, and every
factor meeting `C x` supported in `R x`, gives a local specification. -/
noncomputable def LocalSpec.ofFactors {ι : Type*} {Fa : Type*} [Fintype Fa] (supp : Fa → Finset V)
    (φ : Fa → (V → A) → ℝ) (hφ : ∀ F (σ τ : V → A), (∀ v ∈ supp F, σ v = τ v) → φ F σ = φ F τ)
    (C R : ι → Finset V) (hCR : ∀ x F, (supp F ∩ C x).Nonempty → supp F ⊆ R x) :
    LocalSpec (fun σ => ∏ F, φ F σ) ι where
  C := C
  R := R
  a x σ := ∏ F ∈ univ.filter (fun F => ¬ (supp F ∩ C x).Nonempty), φ F σ
  b x σ := ∏ F ∈ univ.filter (fun F => (supp F ∩ C x).Nonempty), φ F σ
  fac x σ := by
    rw [mul_comm]; exact (Finset.prod_filter_mul_prod_filter_not univ _ _).symm
  a_loc x σ τ h := by
    refine Finset.prod_congr rfl fun F hF => hφ F σ τ fun v hv => h v fun hvC => ?_
    exact (mem_filter.mp hF).2 ⟨v, mem_inter.mpr ⟨hv, hvC⟩⟩
  b_loc x σ τ h := by
    refine Finset.prod_congr rfl fun F hF => hφ F σ τ fun v hv => h v ?_
    exact hCR x F (mem_filter.mp hF).2 hv

/-- The vector representing the `L²(μ)` function `φ`: `√(μ / Σμ) · φ`. -/
noncomputable def emb (μ : (V → A) → ℝ) (φ : (V → A) → ℂ) : GE V A :=
  WithLp.toLp 2 (fun σ => (Real.sqrt (μ σ / ∑ τ, μ τ) : ℂ) * φ σ)

/-- `⟪emb φ, emb ψ⟫ = E_μ[φ̄ ψ]`. -/
lemma inner_emb (hμ : ∀ σ, 0 < μ σ) (φ ψ : (V → A) → ℂ) :
    ⟪emb μ φ, emb μ ψ⟫_ℂ = ∑ σ, ((μ σ / ∑ τ, μ τ : ℝ) : ℂ) * ((starRingEnd ℂ) (φ σ) * ψ σ) := by
  rw [inner_GE]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hS : 0 ≤ ∑ τ, μ τ := Finset.sum_nonneg fun τ _ => (hμ τ).le
  have hs : ((Real.sqrt (μ σ / ∑ τ, μ τ) : ℝ) : ℂ) * (Real.sqrt (μ σ / ∑ τ, μ τ) : ℝ) =
      ((μ σ / ∑ τ, μ τ : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (div_nonneg (hμ σ).le hS)
  simp only [emb, map_mul, Complex.conj_ofReal]
  change _ * _ * (_ * _) = _
  linear_combination ((starRingEnd ℂ) (φ σ) * ψ σ) * hs

/-- `emb φ` depends on `W` when `φ` does. -/
lemma emb_mem (hμ : ∀ σ, 0 < μ σ) [Nonempty (V → A)] {W : Finset V} {φ : (V → A) → ℂ}
    (hφ : ∀ σ σ' : V → A, (∀ v ∈ W, σ v = σ' v) → φ σ = φ σ') : emb μ φ ∈ depG μ W := by
  intro σ σ' h
  have hS : 0 < ∑ τ, μ τ := Finset.sum_pos (fun τ _ => hμ τ) univ_nonempty
  have key : ∀ ρ, dens μ (emb μ φ) ρ = φ ρ / ((Real.sqrt (∑ τ, μ τ) : ℝ) : ℂ) := by
    intro ρ
    have h1 := sqrt_ne hμ ρ
    have h2 : ((Real.sqrt (∑ τ, μ τ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hS).ne'
    simp only [dens, emb]
    change ((Real.sqrt (μ ρ / ∑ τ, μ τ) : ℝ) : ℂ) * φ ρ / _ = _
    rw [Real.sqrt_div' _ hS.le]
    push_cast
    field_simp
  rw [key, key, hφ σ σ' h]

end Gibbs

/-! ## The unconditional statement for finite-spin Gibbs measures on the 4D torus -/

/-- **Covariance decay for a finite-spin local Gibbs measure on `(ℤ/Mℤ)^4`, given only BP.**
Coordinates `Site 4 M × κ` (e.g. links), finite spin space `A`, weight `μ = Π_F φ_F` with
positive factors `φ_F` depending only on `supp F`, every factor meeting a cube `x + [0, n)^4`
supported in `x + [-1, n]^4`. The moves are the heat-bath resamplings of the cubes.
If BP holds — `ϖ Var_μ(f) ≤ w Σ_x ‖f - P_x f‖²` — then for `φ, ψ` depending on supports at
sup-distance `> (k+1) n`,
`|Cov_μ(φ, ψ)| ≤ e^{ϖ/(w M⁴)} e^{-ϖ (k+2)/(w e² q_n n⁴)} σ_μ(φ) σ_μ(ψ)
  + N_φ N_ψ (q_n n⁴)⁻² e^{-(k+2)} ‖φ‖_{L²(μ)} ‖ψ‖_{L²(μ)}`
(stated in the `ℓ²` picture `f = emb μ φ`, where `⟪f, g⟫ = E_μ[φ̄ψ]`, see `inner_emb`). -/
theorem gibbs_cov_decay_torus4 {M : ℕ} [NeZero M] {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A]
    {Fa : Type*} [Fintype Fa] (supp : Fa → Finset (Site 4 M × κ))
    (φF : Fa → (Site 4 M × κ → A) → ℝ) (hpos : ∀ F σ, 0 < φF F σ)
    (hφ : ∀ F (σ τ : Site 4 M × κ → A), (∀ v ∈ supp F, σ v = τ v) → φF F σ = φF F τ)
    {n : ℕ} (hn : 0 < n)
    (hCR : ∀ x F, (supp F ∩ (cube n x ×ˢ univ)).Nonempty → supp F ⊆ reads n x ×ˢ univ)
    {w ϖ : ℝ} (hw : 0 < w) (hϖ : 0 ≤ ϖ)
    (hP : ∀ f : GE (Site 4 M × κ) A,
      ϖ * var (gone fun σ => ∏ F, φF F σ) f ≤
        w * dirichlet (fun x : Site 4 M => kerOp (gker (fun σ => ∏ F, φF F σ)
          (cube n x ×ˢ univ))) f)
    {Sf Sg : Finset (Site 4 M × κ)} {φ ψ : (Site 4 M × κ → A) → ℂ}
    (hφf : ∀ σ σ' : Site 4 M × κ → A, (∀ v ∈ Sf, σ v = σ' v) → φ σ = φ σ')
    (hψg : ∀ σ σ' : Site 4 M × κ → A, (∀ v ∈ Sg, σ v = σ' v) → ψ σ = ψ σ')
    (k : ℕ) (hfar : FarApart Sf Sg ((k + 1) * n)) :
    let μ := fun σ => ∏ F, φF F σ
    let f := emb μ φ
    let g := emb μ ψ
    ‖⟪center (gone μ) f, center (gone μ) g⟫_ℂ‖ ≤
      Real.exp (ϖ / (w * Fintype.card (Site 4 M))) *
          Real.exp (-(ϖ * (k + 2) / (w * Real.exp 2 * (qn n * (n : ℝ) ^ 4)))) *
          ‖center (gone μ) f‖ * ‖center (gone μ) g‖ +
        ‖f‖ * ‖g‖ * (univ.filter fun x : Site 4 M => (Sf ∩ (cube n x ×ˢ univ)).Nonempty).card *
          (univ.filter fun x : Site 4 M => (Sg ∩ (cube n x ×ˢ univ)).Nonempty).card /
          (qn n * (n : ℝ) ^ 4) ^ 2 * Real.exp (-(k + 2 : ℝ)) := by
  intro μ f g
  have hμ : ∀ σ, 0 < μ σ := fun σ => Finset.prod_pos fun F _ => hpos F σ
  let G := LocalSpec.ofFactors (ι := Site 4 M) supp φF hφ (fun x => cube n x ×ˢ univ)
    (fun x => reads n x ×ˢ univ) hCR
  let L := gibbsLocality hμ G
  have hT : TorusGeom L n := ⟨fun _ => rfl, fun _ => rfl⟩
  exact cov_decay_torus4 hn hT (gibbs_projections hμ _) hw hϖ hP
    (emb_mem hμ hφf) (emb_mem hμ hψg) k hfar

/-! ## Axiom audit -/


end APEX.YM.FiniteSpeed

