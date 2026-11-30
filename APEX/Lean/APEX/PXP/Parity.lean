import APEX.PXP.Field

/-!
# PXP-9 follow-up: the parity rule for `Tr (Aₙ + μ Nₙ)^k`

Setting of `APEX.PXP.Field`: `Hf μ n = Aₙ + μ Nₙ` (`Aₙ` = adjacency matrix of the Fibonacci cube,
`Nₙ` = diagonal number operator), `Mf μ k n = Tr (Hf μ n)^k`.

## Proved
* `sg_adj`: the parity sign `sg s = (-1)^{#excited}` flips along every edge of the Fibonacci cube.
* `conj_Hf`: with `S = diag(sg)` (`S² = 1`), `S Hₙ(μ) S = -Hₙ(-μ)` (chiral / bipartite symmetry).
* `Mf_neg`: over every commutative ring `R` and every `μ ∈ R`, `Tr Hₙ(-μ)^k = (-1)^k Tr Hₙ(μ)^k`.
* `Mf_X_comp_neg`: over `ℤ[μ]`, `Mf (-X) k n = (Mf X k n).comp (-X)`.
* **`parity_rule`**: over `ℤ[μ]` (`μ = X`), the coefficient of `μ^j` in `Tr (Aₙ + μ Nₙ)^k` is `0`
  whenever `j + k` is odd; equivalently (`parity_rule'`) every power `μ^j` that occurs has
  `j ≡ k (mod 2)`.
-/

namespace APEX.PXP.Parity

open Finset Matrix APEX.PXP APEX.PXP.Field

variable {R : Type*} [CommRing R]

/-- The parity sign `(-1)^{number of excited sites}`. -/
def sg {n : ℕ} (s : Cfg n) : R := ∏ j, if s.1 j = true then -1 else 1

lemma sg_mul_self {n : ℕ} (s : Cfg n) : sg s * sg s = (1 : R) := by
  unfold sg
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun j _ => ?_
  split_ifs <;> ring

lemma sg_adj {n : ℕ} {a b : Cfg n} (h : Adj a b) : sg b = -(sg a : R) := by
  unfold Adj at h
  obtain ⟨j, hj⟩ := Finset.card_eq_one.1 h
  have hne : ∀ i, i ≠ j → a.1 i = b.1 i := by
    intro i hi
    by_contra hc
    have : i ∈ univ.filter (fun j => a.1 j ≠ b.1 j) := by simp [hc]
    rw [hj] at this; exact hi (Finset.mem_singleton.1 this)
  have hjj : b.1 j = !a.1 j := by
    have : j ∈ univ.filter (fun j => a.1 j ≠ b.1 j) := by rw [hj]; simp
    simp only [mem_filter, mem_univ, true_and] at this
    cases ha : a.1 j <;> cases hb : b.1 j <;> simp_all
  unfold sg
  rw [Fintype.prod_eq_mul_prod_compl j, Fintype.prod_eq_mul_prod_compl j (f := fun i =>
    if a.1 i = true then (-1 : R) else 1)]
  have hrest : (∏ i ∈ ({j} : Finset (Fin n))ᶜ, if b.1 i = true then (-1 : R) else 1) =
      ∏ i ∈ ({j} : Finset (Fin n))ᶜ, if a.1 i = true then (-1 : R) else 1 := by
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [hne i (by simpa using hi)]
  rw [hrest, hjj]
  cases a.1 j <;> simp

lemma not_adj_self {n : ℕ} (a : Cfg n) : ¬ Adj a a := by
  unfold Adj; simp

/-- The parity matrix `S = diag(sg)`. -/
def S (n : ℕ) : Matrix (Cfg n) (Cfg n) R := diagonal sg

lemma S_mul_S (n : ℕ) : S n * S n = (1 : Matrix (Cfg n) (Cfg n) R) := by
  rw [S, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext s; exact sg_mul_self s

/-- **Chiral symmetry**: `S Hₙ(μ) S = -Hₙ(-μ)`. -/
theorem conj_Hf (μ : R) (n : ℕ) : S n * Hf μ n * S n = -Hf (-μ) n := by
  ext a b
  rw [S, Matrix.neg_apply]
  simp only [mul_diagonal, diagonal_mul, Hf, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, diagonal_apply,
    adjMat, relMat, Matrix.of_apply, smul_eq_mul]
  by_cases hab : a = b
  · subst hab
    simp only [not_adj_self, ite_false, Int.cast_zero, zero_add, ite_true]
    have := sg_mul_self (R := R) a
    linear_combination (μ * (nx a : R)) * this
  · simp only [hab, ite_false, mul_zero, add_zero]
    by_cases h : Adj a b
    · simp only [h, ite_true, Int.cast_one, mul_one, sg_adj h]
      have := sg_mul_self (R := R) a
      linear_combination -this
    · simp [h]

lemma conj_pow (n k : ℕ) (H : Matrix (Cfg n) (Cfg n) R) :
    (S n * H * S n) ^ k = S n * H ^ k * S n := by
  induction k with
  | zero => simp [S_mul_S]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc S n * H ^ k * S n * (S n * H * S n) = S n * H ^ k * (S n * S n) * H * S n := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [S_mul_S, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- `Tr Hₙ(-μ)^k = (-1)^k Tr Hₙ(μ)^k` over every commutative ring. -/
theorem Mf_neg (μ : R) (k n : ℕ) : Mf (-μ) k n = (-1) ^ k * Mf μ k n := by
  have h1 : Mf μ k n = trace ((S n * Hf μ n * S n) ^ k) := by
    rw [conj_pow, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, S_mul_S, Matrix.mul_one]
    rfl
  rw [h1, conj_Hf]
  rcases Nat.even_or_odd k with he | ho
  · rw [he.neg_one_pow, he.neg_pow, one_mul]; rfl
  · rw [ho.neg_one_pow, ho.neg_pow, trace_neg, neg_one_mul, neg_neg]; rfl

open Polynomial

lemma Mf_X_comp_neg (k n : ℕ) : Mf (-X : ℤ[X]) k n = (Mf (X : ℤ[X]) k n).comp (-X) := by
  have e : (Mf (X : ℤ[X]) k n).comp (-X) = compRingHom (-X) (Mf (X : ℤ[X]) k n) := rfl
  rw [e]
  unfold Mf
  rw [AddMonoidHom.map_trace]
  congr 1
  have hm : (Hf (X : ℤ[X]) n ^ k).map (compRingHom (-X)) =
      (compRingHom (-X)).mapMatrix (Hf (X : ℤ[X]) n ^ k) := rfl
  rw [hm, map_pow]
  congr 1
  ext a b
  simp [RingHom.mapMatrix_apply, Hf, Matrix.map_apply, diagonal_apply]
  split_ifs <;> simp

lemma coeff_comp_neg_X (p : ℤ[X]) (j : ℕ) : (p.comp (-X)).coeff j = (-1) ^ j * p.coeff j := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, coeff_add, coeff_add, hp, hq]; ring
  | monomial m a =>
    have hc : (-1 : ℤ[X]) ^ m = C ((-1 : ℤ) ^ m) := by simp
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, X_pow_comp, neg_pow, hc, ← mul_assoc,
      ← C_mul, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; ring
    · simp

/-- **Parity rule** (PXP-9 follow-up): in `Tr (Aₙ + μ Nₙ)^k ∈ ℤ[μ]` the coefficient of `μ^j`
vanishes whenever `j + k` is odd. -/
theorem parity_rule (k n j : ℕ) (h : (j + k) % 2 = 1) : (Mf (X : ℤ[X]) k n).coeff j = 0 := by
  have h1 := Mf_neg (X : ℤ[X]) k n
  rw [Mf_X_comp_neg] at h1
  have h2 := congrArg (fun p : ℤ[X] => p.coeff j) h1
  rw [coeff_comp_neg_X] at h2
  set c := (Mf (X : ℤ[X]) k n).coeff j
  have hpow : ((-1 : ℤ[X]) ^ k * Mf X k n).coeff j = (-1) ^ k * c := by
    rcases Nat.even_or_odd k with he | ho
    · rw [he.neg_one_pow, he.neg_one_pow, one_mul, one_mul]
    · rw [ho.neg_one_pow, ho.neg_one_pow, neg_one_mul, neg_one_mul, coeff_neg]
  rw [hpow] at h2
  rcases Nat.even_or_odd k with hk | hk
  · have hj : Odd j := Nat.odd_iff.2 (by rcases hk with ⟨r, hr⟩; omega)
    rw [hk.neg_one_pow, hj.neg_one_pow] at h2; linarith
  · have hj : Even j := Nat.even_iff.2 (by rcases hk with ⟨r, hr⟩; omega)
    rw [hk.neg_one_pow, hj.neg_one_pow] at h2; linarith

/-- Equivalent form: every power `μ^j` occurring in `Tr (Aₙ + μ Nₙ)^k` has `j ≡ k (mod 2)`. -/
theorem parity_rule' (k n j : ℕ) (h : (Mf (X : ℤ[X]) k n).coeff j ≠ 0) : j % 2 = k % 2 := by
  by_contra hc
  exact h (parity_rule k n j (by omega))

end APEX.PXP.Parity

