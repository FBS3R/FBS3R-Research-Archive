import APEX.Cosmology.LensSpectrum
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.Data.Int.Interval

/-!
# Lens-space spectra: one-norm reformulation and the closed generating function

Continuation of `APEX.Cosmology.LensSpectrum` (where `lensMult p q k` is the multiplicity
of the Laplace eigenvalue `k(k+2)` on `L(p,q)`, proved equal to
`#{(i,j) ∈ [0,k]² : p ∣ (k-i-j) + q(j-i)}`).

## Proved here (all `p ≥ 1`, all integers `q`)
* `lensMult_eq_card_ballSet`: `m_k = #{(x,y) ∈ ℤ² : |x|+|y| ≤ k, x+y ≡ k (mod 2), p ∣ x + q y}`.
* `lensMult_add_two`: `m_{k+2} = m_k + N_{p,q}(k+2)`, `lensMult_zero`, `lensMult_one`, where
  `N_{p,q}(r) = normCount p q r = #{(x,y) ∈ ℤ² : |x|+|y| = r, p ∣ x + q y}` counts the points of
  the congruence lattice `Λ_{p,q} = {x + q y ≡ 0 mod p}` on the `ℓ¹`-sphere of radius `r`.
* `normCount_decomp`: residue decomposition
  `N(r) = ∑_{b<p} ∑_{i+j=r} e_{-qb}(i) e_b(j)` with `e_α(n) = #{x : |x| = n, x ≡ α mod p}`.
* `resSeries_mul`: `(∑ e_α(n) tⁿ)(1 - t^p) = t^a + t^{p-a}`, `a = α mod p`.
* **Closed generating function** `molien_closed_form`:
  `(∑_k m_k t^k) · (1 - t²)(1 - t^p)² = P_{p,q}(t) := ∑_{b=0}^{p-1} (t^b + t^{p-b})(t^{c_b} + t^{p-c_b})`,
  `c_b = (q b) mod p`, an identity in `ℤ⟦t⟧`, i.e.
  `F_{p,q}(t) = ∑ m_k t^k = P_{p,q}(t) / ((1-t²)(1-t^p)²)`. (`theta_closed_form` is the same for
  the `ℓ¹` theta series `Θ = ∑ N(r) t^r = F · (1 - t²)`.)
* `numerator_palindromic`, `numerator_coeff_eq_zero`: `P_{p,q}` has degree `≤ 2p` and is
  palindromic: `[t^n]P = [t^{2p-n}]P`.
* **Effective finite-data theorem** `lensMult_eq_of_le`: if `m_k(p,q) = m_k(p,q')` for all
  `k ≤ p` then `m_k(p,q) = m_k(p,q')` for every `k` (the first `p+1` eigenvalue multiplicities
  determine the whole spectrum of `L(p,q)`). Together with the (not formalised) theorem of
  Ikeda–Yamamoto (isospectral 3-dimensional lens spaces are isometric) this gives
  `K(P) ≤ P` (conditional on that theorem only).
* **Linear lower bound** `lens_family_sharp`: for every `m ≥ 4`, `3 ∤ m`, with `p = 4m` and
  `r₀ = 2⌊2m/3⌋ + 2 = 2⌊p/6⌋ + 2`, the lens spaces `L(p,3)` and `L(p,2m-1)` (both generators
  coprime to `p`) are not isometric, have equal `m_k` for all `k < r₀` and differ at `k = r₀`.
  Hence `K(P) ≥ 2⌊P/6⌋ + O(1)`: no sublinear number of eigenvalues suffices
  (`lens_family_1000`: `L(1000,3)`, `L(1000,499)` agree for `k < 334`).

## Numerical law (NOT proved here; exhaustive computation, `p ≤ 1000`)
`k*(p) := ` least `K` with `m_0..m_K` separating all classes of fixed `p` satisfies
`k*(p) ≤ 2⌊p/6⌋ + 2`, with equality iff `p ≡ 4, 8 (mod 12)`, `p ≥ 16` (and `p = 5`), the
extremal pair being unique: `{3, p/2 - 1}`. Consequently `K(P) = 2⌊P*/6⌋ + 2` where `P*` is the
largest `p ≤ P` with `p ≡ 4,8 mod 12` (checked for `16 ≤ P ≤ 1000`; matches `K = 8, 10` at
`P = 20, 30`).

Nothing here uses `native_decide`; no axioms beyond the standard three.
-/

open Finset PowerSeries

namespace APEX.Cosmology.LensSpectrum2

open APEX.Cosmology.LensSpectrum

/-- `omega` after rewriting absolute values as `max`. -/
local macro "aomega" : tactic =>
  `(tactic| ((try simp only [abs_eq_max_neg] at *); omega))

private theorem dvd_lin {p q A B A' B' : ℤ} (h : p ∣ A + q * B) (hA : A' = A) (hB : B' = B) :
    p ∣ A' + q * B' := by
  subst hA; subst hB; exact h

/-! ## The `ℓ¹` reformulation -/

/-- Lattice points of `Λ_{p,q}` in the `ℓ¹` ball of radius `k` with `x + y ≡ k (mod 2)`. -/
def ballSet (p : ℕ) (q : ℤ) (k : ℕ) : Finset (ℤ × ℤ) :=
  (Icc (-(k:ℤ)) k ×ˢ Icc (-(k:ℤ)) k).filter
    (fun v => |v.1| + |v.2| ≤ k ∧ 2 ∣ v.1 + v.2 + k ∧ (p:ℤ) ∣ v.1 + q * v.2)

/-- Lattice points of `Λ_{p,q} = {x + q y ≡ 0 mod p}` on the `ℓ¹` sphere of radius `r`. -/
def normSet (p : ℕ) (q : ℤ) (r : ℕ) : Finset (ℤ × ℤ) :=
  (Icc (-(r:ℤ)) r ×ˢ Icc (-(r:ℤ)) r).filter
    (fun v => |v.1| + |v.2| = r ∧ (p:ℤ) ∣ v.1 + q * v.2)

/-- `N_{p,q}(r)`: number of lattice points of `ℓ¹`-norm `r`. -/
def normCount (p : ℕ) (q : ℤ) (r : ℕ) : ℕ := (normSet p q r).card

theorem lensMult_eq_card_ballSet (p : ℕ) (q : ℤ) (k : ℕ) :
    lensMult p q k = (ballSet p q k).card := by
  unfold lensMult
  apply card_nbij' (fun x : ℕ × ℕ => ((k:ℤ) - x.1 - x.2, (x.2:ℤ) - x.1))
    (fun v : ℤ × ℤ => ((((k:ℤ) - v.1 - v.2) / 2).toNat, (((k:ℤ) - v.1 + v.2) / 2).toNat))
  · rintro ⟨i, j⟩ hx
    simp only [mem_coe, lensSet, mem_filter, mem_product, mem_range] at hx
    obtain ⟨⟨hi, hj⟩, hdv⟩ := hx
    simp only [mem_coe, ballSet, mem_filter, mem_product, mem_Icc]
    refine ⟨⟨⟨by aomega, by aomega⟩, by aomega, by aomega⟩, by aomega, by aomega, ?_⟩
    exact dvd_lin hdv rfl rfl
  · rintro ⟨x, y⟩ hv
    simp only [mem_coe, ballSet, mem_filter, mem_product, mem_Icc] at hv
    obtain ⟨_, hn, hpar, hdv⟩ := hv
    simp only [mem_coe, lensSet, mem_filter, mem_product, mem_range]
    refine ⟨⟨by aomega, by aomega⟩, dvd_lin hdv (by aomega) (by aomega)⟩
  · rintro ⟨i, j⟩ hx
    simp only [mem_coe, lensSet, mem_filter, mem_product, mem_range] at hx
    simp only [Prod.mk.injEq]; omega
  · rintro ⟨x, y⟩ hv
    simp only [mem_coe, ballSet, mem_filter, mem_product, mem_Icc] at hv
    obtain ⟨_, hn, hpar, _⟩ := hv
    simp only [Prod.mk.injEq]; aomega

/-- `m_{k+2} = m_k + N(k+2)`: the `ℓ¹` ball of radius `k+2` is the ball of radius `k` plus the
sphere of radius `k+2` (parity classes). -/
theorem lensMult_add_two (p : ℕ) (q : ℤ) (k : ℕ) :
    lensMult p q (k+2) = lensMult p q k + normCount p q (k+2) := by
  rw [lensMult_eq_card_ballSet, lensMult_eq_card_ballSet, normCount,
    ← card_filter_add_card_filter_not (s := ballSet p q (k+2))
      (fun v => |v.1| + |v.2| = ((k+2 : ℕ) : ℤ)), add_comm]
  congr 2
  · ext ⟨x, y⟩
    simp only [ballSet, mem_filter, mem_product, mem_Icc]
    constructor
    · rintro ⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6, h7⟩, h8⟩
      exact ⟨⟨⟨by aomega, by aomega⟩, by aomega, by aomega⟩, by aomega, by aomega, h7⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6, h7⟩
      exact ⟨⟨⟨⟨by aomega, by aomega⟩, by aomega, by aomega⟩, by aomega, by aomega, h7⟩,
        by aomega⟩
  · ext ⟨x, y⟩
    simp only [ballSet, normSet, mem_filter, mem_product, mem_Icc]
    constructor
    · rintro ⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6, h7⟩, h8⟩
      exact ⟨⟨⟨h1, h2⟩, h3, h4⟩, h8, h7⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h8, h7⟩
      exact ⟨⟨⟨⟨h1, h2⟩, h3, h4⟩, by aomega, by aomega, h7⟩, h8⟩

theorem lensMult_zero (p : ℕ) (q : ℤ) : lensMult p q 0 = normCount p q 0 := by
  rw [lensMult_eq_card_ballSet, normCount]
  apply congrArg Finset.card
  ext ⟨x, y⟩
  simp only [ballSet, normSet, mem_filter, mem_product, mem_Icc]
  constructor
  · rintro ⟨h, h5, _, h7⟩; exact ⟨h, by aomega, h7⟩
  · rintro ⟨h, h5, h7⟩; exact ⟨h, by aomega, by aomega, h7⟩

theorem lensMult_one (p : ℕ) (q : ℤ) : lensMult p q 1 = normCount p q 1 := by
  rw [lensMult_eq_card_ballSet, normCount]
  apply congrArg Finset.card
  ext ⟨x, y⟩
  simp only [ballSet, normSet, mem_filter, mem_product, mem_Icc]
  constructor
  · rintro ⟨h, h5, h6, h7⟩; exact ⟨h, by aomega, h7⟩
  · rintro ⟨h, h5, h7⟩; exact ⟨h, by aomega, by aomega, h7⟩


/-! ## Residue decomposition -/

/-- `e_α(n) = #{x ∈ ℤ : |x| = n, x ≡ α (mod p)}`, written out. -/
def resCount (p : ℕ) (α : ℤ) : ℕ → ℕ
  | 0 => if (p:ℤ) ∣ 0 - α then 1 else 0
  | n+1 => (if (p:ℤ) ∣ ((n:ℤ) + 1) - α then 1 else 0) +
      (if (p:ℤ) ∣ (-((n:ℤ) + 1)) - α then 1 else 0)

theorem resCount_eq_sum (p : ℕ) (α : ℤ) (i r : ℕ) (hi : i ≤ r) :
    resCount p α i = ∑ x ∈ Icc (-(r:ℤ)) r, if |x| = i ∧ (p:ℤ) ∣ x - α then 1 else 0 := by
  rw [← sum_filter_add_sum_filter_not (Icc (-(r:ℤ)) r) (fun x : ℤ => |x| = (i:ℤ))]
  have h0 : ∑ x ∈ (Icc (-(r:ℤ)) r).filter (fun x : ℤ => ¬ |x| = (i:ℤ)),
      (if |x| = i ∧ (p:ℤ) ∣ x - α then 1 else 0) = 0 := by
    apply sum_eq_zero
    intro x hx
    simp only [mem_filter] at hx
    rw [if_neg (fun h => hx.2 h.1)]
  rw [h0, add_zero]
  cases i with
  | zero =>
    have hs : (Icc (-(r:ℤ)) r).filter (fun x => |x| = ((0:ℕ):ℤ)) = {0} := by
      ext x; simp only [mem_filter, mem_Icc, mem_singleton]; constructor
      · rintro ⟨_, h⟩; aomega
      · rintro rfl; refine ⟨⟨by omega, by omega⟩, by simp⟩
    rw [hs, sum_singleton]
    simp [resCount]
  | succ n =>
    have hs : (Icc (-(r:ℤ)) r).filter (fun x => |x| = ((n+1:ℕ):ℤ)) =
        {((n:ℤ) + 1), -((n:ℤ) + 1)} := by
      ext x; simp only [mem_filter, mem_Icc, mem_insert, mem_singleton]; constructor
      · rintro ⟨_, h⟩; aomega
      · rintro (rfl | rfl) <;> refine ⟨⟨by omega, by omega⟩, by aomega⟩
    rw [hs, sum_pair (by omega)]
    have e1 : |((n:ℤ) + 1)| = ((n+1:ℕ):ℤ) := by aomega
    have e2 : |(-((n:ℤ) + 1))| = ((n+1:ℕ):ℤ) := by aomega
    simp only [e1, e2, true_and, resCount]

private theorem inner_antidiag (x y : ℤ) (r : ℕ) (A B : Prop) [Decidable A] [Decidable B] :
    ∑ ij ∈ antidiagonal r, (if |x| = (ij.1:ℤ) ∧ A then 1 else 0) *
      (if |y| = (ij.2:ℤ) ∧ B then 1 else 0) =
    (if |x| + |y| = (r:ℤ) ∧ A ∧ B then 1 else 0 : ℕ) := by
  by_cases hr : |x| + |y| = (r:ℤ)
  · rw [sum_eq_single (|x|.toNat, |y|.toNat)]
    · have hx : |x| = ((|x|.toNat : ℕ) : ℤ) := by aomega
      have hy : |y| = ((|y|.toNat : ℕ) : ℤ) := by aomega
      by_cases hA : A <;> by_cases hB : B <;> simp [hA, hB, hr, ← hx, ← hy]
    · rintro ⟨i, j⟩ _ hne
      by_cases h1 : |x| = (i:ℤ)
      · by_cases h2 : |y| = (j:ℤ)
        · exact absurd (by simp only [Prod.mk.injEq]; aomega) hne
        · simp [h2]
      · simp [h1]
    · intro hn; exact absurd (by rw [mem_antidiagonal]; aomega) hn
  · rw [if_neg (fun h => hr h.1)]
    apply sum_eq_zero
    rintro ⟨i, j⟩ hij
    rw [mem_antidiagonal] at hij
    by_cases h1 : |x| = (i:ℤ)
    · by_cases h2 : |y| = (j:ℤ)
      · exact absurd (by push_cast [← hij]; omega) hr
      · simp [h2]
    · simp [h1]

private theorem small_dvd {p : ℕ} {z : ℤ} (h : (p:ℤ) ∣ z) (h1 : -(p:ℤ) < z) (h2 : z < p) :
    z = 0 :=
  Int.eq_zero_of_abs_lt_dvd h (by aomega)

private theorem outer_res (p : ℕ) (hp : 1 ≤ p) (q x y : ℤ) (C : Prop) [Decidable C] :
    ∑ b ∈ range p, (if C ∧ (p:ℤ) ∣ x - -q * (b:ℤ) ∧ (p:ℤ) ∣ y - (b:ℤ) then 1 else 0 : ℕ) =
      (if C ∧ (p:ℤ) ∣ x + q * y then 1 else 0) := by
  have hp' : (0:ℤ) < p := by omega
  have hr0 := Int.emod_nonneg y (by omega : (p:ℤ) ≠ 0)
  have hr1 := Int.emod_lt_of_pos y hp'
  have hdef := Int.emod_add_mul_ediv y (p:ℤ)
  set b0 := (y % (p:ℤ)).toNat with hb0
  have hb0' : ((b0:ℕ):ℤ) = y % (p:ℤ) := by omega
  have hyb : (p:ℤ) ∣ y - (b0:ℤ) := ⟨y / p, by rw [hb0']; linarith⟩
  rw [sum_eq_single b0]
  · by_cases hC : C
    · have key : (p:ℤ) ∣ x - -q * (b0:ℤ) ↔ (p:ℤ) ∣ x + q * y := by
        have e : x + q * y = (x - -q * (b0:ℤ)) + q * (y - b0) := by ring
        rw [e]
        exact (dvd_add_left (dvd_mul_of_dvd_right hyb q)).symm
      simp only [hC, true_and, hyb, and_true, key]
    · simp [hC]
  · intro b hb hne
    rw [if_neg]
    rintro ⟨_, _, hb'⟩
    have hbp := mem_range.mp hb
    have : (b:ℤ) - b0 = 0 := small_dvd (by
      have := dvd_sub hyb hb'
      convert this using 1; ring) (by omega) (by omega)
    exact hne (by omega)
  · intro hn; exact absurd (mem_range.mpr (by omega)) hn

/-- **Residue decomposition** of the `ℓ¹` sphere count. -/
theorem normCount_decomp (p : ℕ) (hp : 1 ≤ p) (q : ℤ) (r : ℕ) :
    normCount p q r = ∑ b ∈ range p, ∑ ij ∈ antidiagonal r,
      resCount p (-q * b) ij.1 * resCount p b ij.2 := by
  have step : ∀ b ∈ range p, ∑ ij ∈ antidiagonal r,
      resCount p (-q * b) ij.1 * resCount p b ij.2 =
      ∑ x ∈ Icc (-(r:ℤ)) r, ∑ y ∈ Icc (-(r:ℤ)) r, ∑ ij ∈ antidiagonal r,
        (if |x| = (ij.1:ℤ) ∧ (p:ℤ) ∣ x - -q * (b:ℤ) then 1 else 0) *
        (if |y| = (ij.2:ℤ) ∧ (p:ℤ) ∣ y - (b:ℤ) then 1 else 0) := by
    intro b _
    calc ∑ ij ∈ antidiagonal r, resCount p (-q * b) ij.1 * resCount p b ij.2
        = ∑ ij ∈ antidiagonal r, ∑ x ∈ Icc (-(r:ℤ)) r, ∑ y ∈ Icc (-(r:ℤ)) r,
            (if |x| = (ij.1:ℤ) ∧ (p:ℤ) ∣ x - -q * (b:ℤ) then 1 else 0) *
            (if |y| = (ij.2:ℤ) ∧ (p:ℤ) ∣ y - (b:ℤ) then 1 else 0) := by
          apply sum_congr rfl
          intro ij hij
          rw [mem_antidiagonal] at hij
          rw [resCount_eq_sum p _ ij.1 r (by omega), resCount_eq_sum p _ ij.2 r (by omega),
            sum_mul_sum]
      _ = _ := by
          rw [sum_comm]
          exact sum_congr rfl (fun x _ => sum_comm)
  refine Eq.trans ?_ (sum_congr (M := ℕ) (s₁ := range p) rfl step).symm
  rw [normCount, normSet, card_filter, sum_product]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← outer_res p hp q x y (|x| + |y| = (r:ℤ))]
  refine sum_congr rfl fun b _ => ?_
  rw [inner_antidiag]

/-! ## Generating functions -/

/-- `Θ_{p,q}(t) = ∑_r N_{p,q}(r) t^r`, the `ℓ¹` theta series of `Λ_{p,q}`. -/
noncomputable def thetaSeries (p : ℕ) (q : ℤ) : ℤ⟦X⟧ := mk fun r => (normCount p q r : ℤ)

/-- `F_{p,q}(t) = ∑_k m_k t^k`, the spectral (Molien-type) generating function of `L(p,q)`. -/
noncomputable def molienSeries (p : ℕ) (q : ℤ) : ℤ⟦X⟧ := mk fun k => (lensMult p q k : ℤ)

/-- `E_α(t) = ∑_n e_α(n) tⁿ`. -/
noncomputable def resSeries (p : ℕ) (α : ℤ) : ℤ⟦X⟧ := mk fun n => (resCount p α n : ℤ)

/-- `S_α(t) = t^a + t^{p-a}`, `a = α mod p ∈ [0,p)`. -/
noncomputable def sPoly (p : ℕ) (α : ℤ) : ℤ⟦X⟧ := X ^ (α % (p:ℤ)).toNat + X ^ (p - (α % (p:ℤ)).toNat)

theorem theta_eq_sum (p : ℕ) (hp : 1 ≤ p) (q : ℤ) :
    thetaSeries p q = ∑ b ∈ range p, resSeries p (-q * b) * resSeries p b := by
  ext n
  rw [thetaSeries, coeff_mk, map_sum, normCount_decomp p hp q n]
  push_cast
  apply sum_congr rfl
  intro b _
  rw [coeff_mul]
  simp only [resSeries, coeff_mk]

private theorem dvd_shift {p : ℕ} {α z : ℤ} :
    (p:ℤ) ∣ z - α ↔ (p:ℤ) ∣ z - α % (p:ℤ) := by
  have e : z - α % (p:ℤ) = (z - α) + (p:ℤ) * (α / p) := by
    have := Int.emod_add_mul_ediv α (p:ℤ); linarith
  rw [e, dvd_add_left (dvd_mul_right _ _)]

private theorem small_iff {p : ℕ} {z : ℤ} (h1 : -(p:ℤ) < z) (h2 : z < p) :
    (p:ℤ) ∣ z ↔ z = 0 :=
  ⟨fun h => small_dvd h h1 h2, fun h => h ▸ dvd_zero _⟩

theorem resSeries_mul (p : ℕ) (hp : 1 ≤ p) (α : ℤ) :
    resSeries p α * (1 - X ^ p) = sPoly p α := by
  have hp' : (0:ℤ) < p := by omega
  obtain ⟨a, ha⟩ : ∃ a, a = α % (p:ℤ) := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := ha ▸ Int.emod_nonneg α (by omega : (p:ℤ) ≠ 0)
  have ha1 : a < p := ha ▸ Int.emod_lt_of_pos α hp'
  have sh : ∀ z : ℤ, (p:ℤ) ∣ z - α ↔ (p:ℤ) ∣ z - a := fun z => by rw [dvd_shift, ← ha]
  -- the three evaluations of `e_α`
  have e0 : (resCount p α 0 : ℤ) = if a = 0 then 1 else 0 := by
    have key : (p:ℤ) ∣ 0 - α ↔ a = 0 := by
      rw [sh, small_iff (by omega) (by omega)]; omega
    simp only [resCount]
    by_cases h : a = 0
    · rw [if_pos (key.2 h), if_pos h]; simp
    · rw [if_neg (fun h' => h (key.1 h')), if_neg h]; simp
  have eS : ∀ n : ℕ, 1 ≤ n → n < p →
      (resCount p α n : ℤ) = (if (n:ℤ) = a then 1 else 0) + (if (n:ℤ) = p - a then 1 else 0) := by
    intro n h1 h2
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have k1 : (p:ℤ) ∣ ((m:ℤ) + 1) - α ↔ (m:ℤ) + 1 = a := by
      rw [sh, small_iff (by omega) (by omega)]; omega
    have k2 : (p:ℤ) ∣ (-((m:ℤ) + 1)) - α ↔ (m:ℤ) + 1 = p - a := by
      rw [sh, ← dvd_add_self_right, small_iff (by omega) (by omega)]; omega
    simp only [resCount]
    push_cast
    congr 1
    · by_cases h : (m:ℤ) + 1 = a
      · rw [if_pos (k1.2 h), if_pos h]
      · rw [if_neg (fun h' => h (k1.1 h')), if_neg h]
    · by_cases h : (m:ℤ) + 1 = p - a
      · rw [if_pos (k2.2 h), if_pos h]
      · rw [if_neg (fun h' => h (k2.1 h')), if_neg h]
  have eP : (resCount p α p : ℤ) = 2 * (if a = 0 then 1 else 0) := by
    obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := ⟨p - 1, by omega⟩
    have k1 : (p:ℤ) ∣ ((m:ℤ) + 1) - α ↔ a = 0 := by
      rw [sh, ← dvd_sub_self_right, small_iff (by omega) (by omega)]; omega
    have k2 : (p:ℤ) ∣ (-((m:ℤ) + 1)) - α ↔ a = 0 := by
      rw [sh, ← dvd_add_self_right, small_iff (by omega) (by omega)]; omega
    have hmp : resCount p α p = resCount p α (m + 1) := by rw [hm]
    rw [hmp]; simp only [resCount]
    by_cases h : a = 0
    · rw [if_pos (k1.2 h), if_pos (k2.2 h), if_pos h]; norm_num
    · rw [if_neg (fun h' => h (k1.1 h')), if_neg (fun h' => h (k2.1 h')), if_neg h]; norm_num
  have ePer : ∀ n : ℕ, 1 ≤ n → (resCount p α (n + p) : ℤ) = resCount p α n := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have : m + 1 + p = (m + p) + 1 := by omega
    rw [this]; simp only [resCount]
    push_cast
    have d1 : (p:ℤ) ∣ ((m:ℤ) + p + 1) - α ↔ (p:ℤ) ∣ ((m:ℤ) + 1) - α := by
      have e : ((m:ℤ) + p + 1) - α = (((m:ℤ) + 1) - α) + p * 1 := by ring
      rw [e, dvd_add_left (dvd_mul_right _ _)]
    have d2 : (p:ℤ) ∣ (-((m:ℤ) + p + 1)) - α ↔ (p:ℤ) ∣ (-((m:ℤ) + 1)) - α := by
      have e : (-((m:ℤ) + p + 1)) - α = ((-((m:ℤ) + 1)) - α) + p * (-1) := by ring
      rw [e, dvd_add_left (dvd_mul_right _ _)]
    by_cases g1 : (p:ℤ) ∣ ((m:ℤ) + 1) - α
    · rw [if_pos (d1.2 g1), if_pos g1]
      by_cases g2 : (p:ℤ) ∣ (-((m:ℤ) + 1)) - α
      · rw [if_pos (d2.2 g2), if_pos g2]
      · rw [if_neg (fun h' => g2 (d2.1 h')), if_neg g2]
    · rw [if_neg (fun h' => g1 (d1.1 h')), if_neg g1]
      by_cases g2 : (p:ℤ) ∣ (-((m:ℤ) + 1)) - α
      · rw [if_pos (d2.2 g2), if_pos g2]
      · rw [if_neg (fun h' => g2 (d2.1 h')), if_neg g2]
  ext n
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', sPoly, map_add, coeff_X_pow, coeff_X_pow,
    ← ha]
  simp only [resSeries, coeff_mk]
  have hat : ((a.toNat : ℕ) : ℤ) = a := by omega
  rcases Nat.lt_or_ge n p with hn | hn
  · rw [if_neg (by omega)]
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; rw [e0]
      by_cases h : a = 0
      · rw [if_pos h, if_pos (by omega), if_neg (by omega)]; simp
      · rw [if_neg h, if_neg (by omega), if_neg (by omega)]; simp
    · rw [sub_zero, eS n h0 hn]
      congr 1
      · by_cases h : (n:ℤ) = a
        · rw [if_pos h, if_pos (by omega)]
        · rw [if_neg h, if_neg (by omega)]
      · by_cases h : (n:ℤ) = p - a
        · rw [if_pos h, if_pos (by omega)]
        · rw [if_neg h, if_neg (by omega)]
  · rw [if_pos hn]
    rcases Nat.eq_or_lt_of_le hn with h | h
    · subst h; rw [Nat.sub_self, e0, eP]
      by_cases h : a = 0
      · rw [if_pos h, if_neg (by omega), if_pos (by omega)]; simp
      · rw [if_neg h, if_neg (by omega), if_neg (by omega)]; simp
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + p := ⟨n - p, by omega⟩
      rw [Nat.add_sub_cancel, ePer m (by omega), if_neg (by omega), if_neg (by omega)]
      simp

/-- **Closed form of the `ℓ¹` theta series**: `Θ_{p,q}(t) (1 - t^p)² = ∑_{b<p} S_{-qb}(t) S_b(t)`. -/
theorem theta_closed_form (p : ℕ) (hp : 1 ≤ p) (q : ℤ) :
    thetaSeries p q * (1 - X ^ p) ^ 2 = ∑ b ∈ range p, sPoly p (-q * b) * sPoly p b := by
  rw [theta_eq_sum p hp, sum_mul]
  apply sum_congr rfl
  intro b _
  rw [← resSeries_mul p hp, ← resSeries_mul p hp]
  ring

theorem molien_mul (p : ℕ) (q : ℤ) : molienSeries p q * (1 - X ^ 2) = thetaSeries p q := by
  ext n
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow']
  simp only [molienSeries, thetaSeries, coeff_mk]
  match n with
  | 0 => simp [lensMult_zero]
  | 1 => simp [lensMult_one]
  | k + 2 => rw [if_pos (by omega), Nat.add_sub_cancel, lensMult_add_two]; push_cast; ring

/-- The numerator `P_{p,q}(t) = ∑_{b<p} (t^{a_b} + t^{p-a_b})(t^b + t^{p-b})`, `a_b = -qb mod p`. -/
noncomputable def numerator (p : ℕ) (q : ℤ) : ℤ⟦X⟧ := ∑ b ∈ range p, sPoly p (-q * b) * sPoly p b

/-- **Closed form of the spectral generating function**:
`(∑_k m_k(p,q) t^k) · (1 - t²)(1 - t^p)² = P_{p,q}(t)`. -/
theorem molien_closed_form (p : ℕ) (hp : 1 ≤ p) (q : ℤ) :
    molienSeries p q * ((1 - X ^ 2) * (1 - X ^ p) ^ 2) = numerator p q := by
  rw [← mul_assoc, molien_mul, theta_closed_form p hp, numerator]

theorem sPoly_neg (p : ℕ) (hp : 1 ≤ p) (α : ℤ) : sPoly p (-α) = sPoly p α := by
  have hp' : (0:ℤ) < p := by omega
  have ha0 := Int.emod_nonneg α (by omega : (p:ℤ) ≠ 0)
  have ha1 := Int.emod_lt_of_pos α hp'
  have hdef := Int.emod_add_mul_ediv α (p:ℤ)
  have hb0 := Int.emod_nonneg (-α) (by omega : (p:ℤ) ≠ 0)
  have hb1 := Int.emod_lt_of_pos (-α) hp'
  have hdef' := Int.emod_add_mul_ediv (-α) (p:ℤ)
  -- `(-α) % p + α % p ∈ {0, p}`
  have hs : (p:ℤ) ∣ (-α) % (p:ℤ) + α % (p:ℤ) :=
    ⟨-(-α / p) - α / p, by linarith⟩
  have hcases : (-α) % (p:ℤ) + α % (p:ℤ) = 0 ∨ (-α) % (p:ℤ) + α % (p:ℤ) = p := by
    rcases eq_or_ne ((-α) % (p:ℤ) + α % (p:ℤ)) 0 with h | h
    · exact Or.inl h
    · right
      have := small_dvd (z := (-α) % (p:ℤ) + α % (p:ℤ) - p)
        (by have := dvd_sub hs (dvd_refl (p:ℤ)); exact this) (by omega) (by omega)
      omega
  unfold sPoly
  rcases hcases with h | h
  · have h1 : ((-α) % (p:ℤ)).toNat = 0 := by omega
    have h2 : (α % (p:ℤ)).toNat = 0 := by omega
    rw [h1, h2]
  · have h1 : ((-α) % (p:ℤ)).toNat = p - (α % (p:ℤ)).toNat := by omega
    have h2 : p - (p - (α % (p:ℤ)).toNat) = (α % (p:ℤ)).toNat := by omega
    rw [h1, h2, add_comm]

/-- The numerator in the familiar form
`P_{p,q}(t) = ∑_{b=0}^{p-1} (t^b + t^{p-b})(t^{c_b} + t^{p-c_b})`, `c_b = (q b) mod p`. -/
theorem numerator_eq (p : ℕ) (hp : 1 ≤ p) (q : ℤ) :
    numerator p q = ∑ b ∈ range p, (X ^ b + X ^ (p - b)) *
      (X ^ ((q * b) % (p:ℤ)).toNat + X ^ (p - ((q * b) % (p:ℤ)).toNat)) := by
  rw [numerator]
  apply sum_congr rfl
  intro b hb
  have hbp := mem_range.mp hb
  rw [show -q * (b:ℤ) = -(q * b) by ring, sPoly_neg p hp, mul_comm]
  unfold sPoly
  have : ((b:ℤ) % (p:ℤ)).toNat = b := by
    rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
  rw [this]

/-! ## Palindromy of the numerator and the effective theorem -/

private theorem coeff_pair (p a c n : ℕ) (_ha : a ≤ p) (_hc : c ≤ p) :
    coeff n ((X ^ a + X ^ (p - a) : ℤ⟦X⟧) * (X ^ c + X ^ (p - c))) =
      (if n = a + c then 1 else 0) + (if n = a + (p - c) then 1 else 0) +
      (if n = (p - a) + c then 1 else 0) + (if n = (p - a) + (p - c) then 1 else 0) := by
  simp only [add_mul, mul_add, ← pow_add, map_add, coeff_X_pow]
  ring

private theorem coeff_pair_palin (p a c n : ℕ) (ha : a ≤ p) (hc : c ≤ p) (hn : n ≤ 2 * p) :
    coeff n ((X ^ a + X ^ (p - a) : ℤ⟦X⟧) * (X ^ c + X ^ (p - c))) =
      coeff (2 * p - n) ((X ^ a + X ^ (p - a) : ℤ⟦X⟧) * (X ^ c + X ^ (p - c))) := by
  rw [coeff_pair p a c n ha hc, coeff_pair p a c _ ha hc]
  split_ifs <;> omega

private theorem coeff_pair_zero (p a c n : ℕ) (ha : a ≤ p) (hc : c ≤ p) (hn : 2 * p < n) :
    coeff n ((X ^ a + X ^ (p - a) : ℤ⟦X⟧) * (X ^ c + X ^ (p - c))) = 0 := by
  rw [coeff_pair p a c n ha hc]
  split_ifs <;> omega

private theorem sPoly_le (p : ℕ) (hp : 1 ≤ p) (α : ℤ) : (α % (p:ℤ)).toNat ≤ p := by
  have := Int.emod_lt_of_pos α (by omega : (0:ℤ) < p); omega

/-- `P_{p,q}` is palindromic of degree `2p`: `[t^n]P = [t^{2p-n}]P`. -/
theorem numerator_palindromic (p : ℕ) (hp : 1 ≤ p) (q : ℤ) (n : ℕ) (hn : n ≤ 2 * p) :
    coeff n (numerator p q) = coeff (2 * p - n) (numerator p q) := by
  rw [numerator, map_sum, map_sum]
  apply sum_congr rfl
  intro b _
  exact coeff_pair_palin p _ _ n (sPoly_le p hp _) (sPoly_le p hp _) hn

theorem numerator_coeff_eq_zero (p : ℕ) (hp : 1 ≤ p) (q : ℤ) (n : ℕ) (hn : 2 * p < n) :
    coeff n (numerator p q) = 0 := by
  rw [numerator, map_sum]
  apply sum_eq_zero
  intro b _
  exact coeff_pair_zero p _ _ n (sPoly_le p hp _) (sPoly_le p hp _) hn

private theorem coeff_mul_eq_of_low (φ ψ χ : ℤ⟦X⟧) (n : ℕ)
    (h : ∀ i ≤ n, coeff i φ = coeff i ψ) : coeff n (φ * χ) = coeff n (ψ * χ) := by
  rw [coeff_mul, coeff_mul]
  apply sum_congr rfl
  intro ij hij
  rw [mem_antidiagonal] at hij
  rw [h ij.1 (by omega)]

/-- The `ℓ¹` theta series of `Λ_{p,q}` is determined by `N(0), …, N(p)`. -/
theorem theta_eq_of_le (p : ℕ) (hp : 1 ≤ p) (q q' : ℤ)
    (h : ∀ r ≤ p, normCount p q r = normCount p q' r) :
    thetaSeries p q = thetaSeries p q' := by
  set D : ℤ⟦X⟧ := (1 - X ^ p) ^ 2 with hD
  have low : ∀ n ≤ p, coeff n (thetaSeries p q * D) = coeff n (thetaSeries p q' * D) := by
    intro n hn
    apply coeff_mul_eq_of_low
    intro i hi
    simp only [thetaSeries, coeff_mk]
    rw [h i (by omega)]
  have hPP : thetaSeries p q * D = thetaSeries p q' * D := by
    ext n
    rcases Nat.lt_or_ge (2 * p) n with h2 | h2
    · rw [hD, theta_closed_form p hp, theta_closed_form p hp]
      rw [← numerator, ← numerator, numerator_coeff_eq_zero p hp q n h2,
        numerator_coeff_eq_zero p hp q' n h2]
    · rcases Nat.lt_or_ge p n with h3 | h3
      · rw [hD, theta_closed_form p hp, theta_closed_form p hp, ← numerator, ← numerator,
          numerator_palindromic p hp q n h2, numerator_palindromic p hp q' n h2,
          numerator, numerator, ← theta_closed_form p hp, ← theta_closed_form p hp, ← hD]
        exact low _ (by omega)
      · exact low n h3
  have hD0 : D ≠ 0 := by
    intro h0
    have := congrArg (coeff 0) h0
    rw [hD, coeff_zero_eq_constantCoeff_apply] at this
    simp [map_pow, map_sub, show p ≠ 0 by omega] at this
  exact mul_right_cancel₀ hD0 hPP

/-- **Effective finite-data theorem.** For every `p ≥ 1` and all integers `q, q'`: if the first
`p+1` eigenvalue multiplicities of `L(p,q)` and `L(p,q')` agree (`m_k` for `k ≤ p`), then all of
them agree (`L(p,q)` and `L(p,q')` are isospectral). -/
theorem lensMult_eq_of_le (p : ℕ) (hp : 1 ≤ p) (q q' : ℤ)
    (h : ∀ k ≤ p, lensMult p q k = lensMult p q' k) :
    ∀ k, lensMult p q k = lensMult p q' k := by
  have hN : ∀ r ≤ p, normCount p q r = normCount p q' r := by
    intro r hr
    match r with
    | 0 => rw [← lensMult_zero, ← lensMult_zero]; exact h 0 (by omega)
    | 1 => rw [← lensMult_one, ← lensMult_one]; exact h 1 hr
    | k + 2 =>
      have h1 := h (k+2) hr
      have h2 := h k (by omega)
      rw [lensMult_add_two, lensMult_add_two] at h1
      omega
  have hT := theta_eq_of_le p hp q q' hN
  have hall : ∀ r, normCount p q r = normCount p q' r := by
    intro r
    have := congrArg (coeff r) hT
    simp only [thetaSeries, coeff_mk] at this
    exact_mod_cast this
  have two : ∀ k, lensMult p q k = lensMult p q' k ∧ lensMult p q (k+1) = lensMult p q' (k+1) := by
    intro k
    induction k with
    | zero => exact ⟨by rw [lensMult_zero, lensMult_zero, hall],
        by rw [lensMult_one, lensMult_one, hall]⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [lensMult_add_two, lensMult_add_two, ih.1, hall]
  exact fun k => (two k).1

/-- Isospectrality is decided by the first `p+1` multiplicities. -/
theorem isospectral_iff_le (p : ℕ) (hp : 1 ≤ p) (q q' : ℤ) :
    (∀ k, lensMult p q k = lensMult p q' k) ↔ (∀ k ≤ p, lensMult p q k = lensMult p q' k) :=
  ⟨fun h k _ => h k, lensMult_eq_of_le p hp q q'⟩


/-! ## Linear lower bound: the extremal family `L(4m,3)`, `L(4m,2m-1)` -/

/-- Minimal `ℓ¹` norm on the line `x + 3y = 4m` (`3 ∤ m`) is `2⌊2m/3⌋ + 2`. -/
private theorem norm_lb3 (m : ℕ) (h3 : ¬ 3 ∣ m) (x y : ℤ) (hxy : x + 3 * y = 4 * m) :
    ((2 * (2 * m / 3) + 2 : ℕ) : ℤ) ≤ |x| + |y| := by
  obtain ⟨n, hn⟩ : ∃ n, m = 3 * n + 1 ∨ m = 3 * n + 2 := ⟨m / 3, by omega⟩
  rcases hn with rfl | rfl
  · rw [show 2 * (3 * n + 1) / 3 = 2 * n by omega]; push_cast at hxy ⊢; aomega
  · rw [show 2 * (3 * n + 2) / 3 = 2 * n + 1 by omega]; push_cast at hxy ⊢; aomega

/-- Points of `Λ_{4m,3}` of norm `< 2⌊2m/3⌋+2` lie on the line `x + 3y = 0`. -/
private theorem trivial3 (m : ℕ) (hm : 4 ≤ m) (h3 : ¬ 3 ∣ m) (x y : ℤ)
    (hn : |x| + |y| < ((2 * (2 * m / 3) + 2 : ℕ) : ℤ)) (hd : (4 * (m:ℤ)) ∣ x + 3 * y) :
    x + 3 * y = 0 := by
  obtain ⟨t, ht⟩ := hd
  rcases lt_trichotomy t 0 with h | h | h
  · rcases lt_or_eq_of_le (show t ≤ -1 by omega) with h' | h'
    · have : 4 * (m:ℤ) * t ≤ -(8 * m) := by nlinarith
      aomega
    · subst h'
      have := norm_lb3 m h3 (-x) (-y) (by linarith)
      rw [abs_neg, abs_neg] at this; aomega
  · subst h; simpa using ht
  · rcases lt_or_eq_of_le (show 1 ≤ t by omega) with h' | h'
    · have : 4 * (m:ℤ) * t ≥ 8 * m := by nlinarith
      aomega
    · subst h'
      have := norm_lb3 m h3 x y (by linarith)
      omega

/-- Points of `Λ_{4m,2m-1}` of norm `< 2m` are of the form `(2s, 2s)`. -/
private theorem trivialQ (m : ℕ) (u v : ℤ) (hn : |u| + |v| < 2 * (m:ℤ))
    (hd : (4 * (m:ℤ)) ∣ u + (2 * (m:ℤ) - 1) * v) : u = v ∧ 2 ∣ v := by
  obtain ⟨t, ht⟩ := hd
  have key : u - v = 2 * (m:ℤ) * (2 * t - v) := by linarith
  rcases lt_trichotomy (2 * t - v) 0 with h | h | h
  · have : 2 * (m:ℤ) * (2 * t - v) ≤ -(2 * m) := by nlinarith
    aomega
  · rw [h, mul_zero] at key
    exact ⟨by omega, ⟨t, by omega⟩⟩
  · have : 2 * (m:ℤ) * (2 * t - v) ≥ 2 * m := by nlinarith
    aomega

private theorem normCount_family_eq (m : ℕ) (hm : 4 ≤ m) (h3 : ¬ 3 ∣ m) (r : ℕ)
    (hr : r < 2 * (2 * m / 3) + 2) :
    normCount (4 * m) 3 r = normCount (4 * m) (2 * (m:ℤ) - 1) r := by
  unfold normCount
  apply card_nbij' (fun w : ℤ × ℤ => (2 * w.2, 2 * w.2))
    (fun w : ℤ × ℤ => (-3 * (w.2 / 2), w.2 / 2))
  · rintro ⟨x, y⟩ hw
    simp only [mem_coe, normSet, mem_filter, mem_product, mem_Icc] at hw ⊢
    obtain ⟨_, hn, hd⟩ := hw
    push_cast at hd
    have h0 := trivial3 m hm h3 x y (by omega) hd
    refine ⟨⟨⟨by aomega, by aomega⟩, by aomega, by aomega⟩, by aomega, ⟨y, by push_cast; ring⟩⟩
  · rintro ⟨u, v⟩ hw
    simp only [mem_coe, normSet, mem_filter, mem_product, mem_Icc] at hw ⊢
    obtain ⟨_, hn, hd⟩ := hw
    push_cast at hd
    obtain ⟨h1, h2⟩ := trivialQ m u v (by omega) hd
    refine ⟨⟨⟨by aomega, by aomega⟩, by aomega, by aomega⟩, by aomega, ⟨0, by ring⟩⟩
  · rintro ⟨x, y⟩ hw
    simp only [mem_coe, normSet, mem_filter, mem_product, mem_Icc] at hw
    obtain ⟨_, hn, hd⟩ := hw
    push_cast at hd
    have h0 := trivial3 m hm h3 x y (by omega) hd
    simp only [Prod.mk.injEq]; omega
  · rintro ⟨u, v⟩ hw
    simp only [mem_coe, normSet, mem_filter, mem_product, mem_Icc] at hw
    obtain ⟨_, hn, hd⟩ := hw
    push_cast at hd
    obtain ⟨h1, h2⟩ := trivialQ m u v (by omega) hd
    simp only [Prod.mk.injEq]; omega

private theorem normCount_family_lt (m : ℕ) (hm : 4 ≤ m) (h3 : ¬ 3 ∣ m) :
    normCount (4 * m) (2 * (m:ℤ) - 1) (2 * (2 * m / 3) + 2) <
      normCount (4 * m) 3 (2 * (2 * m / 3) + 2) := by
  set r0 := 2 * (2 * m / 3) + 2 with hr0
  have hr0m : r0 < 2 * m := by omega
  unfold normCount
  set g : ℤ × ℤ → ℤ × ℤ := fun w => (-3 * (w.2 / 2), w.2 / 2) with hg
  have hinj : Set.InjOn g (normSet (4 * m) (2 * (m:ℤ) - 1) r0 : Set (ℤ × ℤ)) := by
    rintro ⟨u, v⟩ hw ⟨u', v'⟩ hw' he
    simp only [mem_coe, normSet, mem_filter, mem_product, mem_Icc] at hw hw'
    obtain ⟨_, hn, hd⟩ := hw
    obtain ⟨_, hn', hd'⟩ := hw'
    push_cast at hd hd'
    obtain ⟨h1, h2⟩ := trivialQ m u v (by omega) hd
    obtain ⟨h1', h2'⟩ := trivialQ m u' v' (by omega) hd'
    simp only [hg, Prod.mk.injEq] at he
    simp only [Prod.mk.injEq]; omega
  rw [← card_image_of_injOn hinj]
  apply card_lt_card
  rw [ssubset_iff_of_subset]
  · refine ⟨(4 * (m:ℤ) - 3 * ((2 * (2 * m / 3) + 1 : ℕ) : ℤ), ((2 * (2 * m / 3) + 1 : ℕ) : ℤ)),
      ?_, ?_⟩
    · simp only [normSet, mem_filter, mem_product, mem_Icc]
      obtain ⟨n, hn⟩ : ∃ n, m = 3 * n + 1 ∨ m = 3 * n + 2 := ⟨m / 3, by omega⟩
      have hc : (m = 3 * n + 1 ∧ 2 * m / 3 = 2 * n) ∨ (m = 3 * n + 2 ∧ 2 * m / 3 = 2 * n + 1) := by
        omega
      rw [hr0]
      rcases hc with ⟨hm1, hc⟩ | ⟨hm1, hc⟩ <;> rw [hc] <;> subst hm1 <;>
        refine ⟨⟨⟨by omega, by omega⟩, by omega, by omega⟩, by aomega, ⟨1, by push_cast; ring⟩⟩
    · intro hmem
      rw [mem_image] at hmem
      obtain ⟨⟨u, v⟩, _, he⟩ := hmem
      simp only [hg, Prod.mk.injEq] at he
      omega
  · intro w hw
    rw [mem_image] at hw
    obtain ⟨⟨u, v⟩, hw, rfl⟩ := hw
    simp only [hg, normSet, mem_filter, mem_product, mem_Icc] at hw ⊢
    obtain ⟨_, hn, hd⟩ := hw
    push_cast at hd
    obtain ⟨h1, h2⟩ := trivialQ m u v (by omega) hd
    refine ⟨⟨⟨by aomega, by aomega⟩, by aomega, by aomega⟩, by aomega, ⟨0, by ring⟩⟩

private theorem not_dvd_small (m : ℕ) (z : ℤ) (h0 : 0 < z) (h1 : z < 4 * m) :
    ¬ ((4 * m : ℕ) : ℤ) ∣ z := fun h =>
  absurd (small_dvd h (by push_cast; omega) (by push_cast; omega)) (by omega)

/-- **Linear lower bound (sharpness family).** For every `m ≥ 4` with `3 ∤ m`, put `p = 4m` and
`r₀ = 2⌊2m/3⌋ + 2 = 2⌊p/6⌋ + 2`. Then `L(p,3)` and `L(p,2m-1)` are genuine lens spaces
(`3` and `2m-1` are coprime to `p`), they are not isometric, their multiplicities `m_k` agree
for all `k < r₀`, and differ at `k = r₀`. Hence any bound `K(P)` such that the first `K(P)+1`
multiplicities separate all lens spaces `L(p,·)`, `p ≤ P`, satisfies `K(P) ≥ 2⌊P'/6⌋ + 2` for
the largest such `P' = 4m ≤ P`: `K(P)` grows at least linearly, like `P/3`. -/
theorem lens_family_sharp (m : ℕ) (hm : 4 ≤ m) (h3 : ¬ 3 ∣ m) :
    Nat.Coprime 3 (4 * m) ∧ Nat.Coprime (2 * m - 1) (4 * m) ∧
    ¬ LensEquiv (4 * m) 3 (2 * (m:ℤ) - 1) ∧
    (∀ k < 2 * (2 * m / 3) + 2, lensMult (4 * m) 3 k = lensMult (4 * m) (2 * (m:ℤ) - 1) k) ∧
    lensMult (4 * m) 3 (2 * (2 * m / 3) + 2) ≠
      lensMult (4 * m) (2 * (m:ℤ) - 1) (2 * (2 * m / 3) + 2) := by
  have heq : ∀ k < 2 * (2 * m / 3) + 2,
      lensMult (4 * m) 3 k = lensMult (4 * m) (2 * (m:ℤ) - 1) k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      match k with
      | 0 => rw [lensMult_zero, lensMult_zero, normCount_family_eq m hm h3 0 hk]
      | 1 => rw [lensMult_one, lensMult_one, normCount_family_eq m hm h3 1 hk]
      | j + 2 =>
        rw [lensMult_add_two, lensMult_add_two, ih j (by omega) (by omega),
          normCount_family_eq m hm h3 (j+2) hk]
  refine ⟨?_, ?_, ?_, heq, ?_⟩
  · rw [Nat.Coprime, Nat.gcd_rec]
    rcases (show 4 * m % 3 = 1 ∨ 4 * m % 3 = 2 by omega) with h | h <;> rw [h] <;> rfl
  · have e : 4 * m = 2 + 2 * (2 * m - 1) := by omega
    rw [e, Nat.Coprime, Nat.gcd_rec, Nat.add_mul_mod_self_right,
      show 2 % (2 * m - 1) = 2 from Nat.mod_eq_of_lt (by omega), Nat.gcd_rec,
      show (2 * m - 1) % 2 = 1 by omega]
    rfl
  · unfold LensEquiv
    rintro (h | h | h | h)
    · exact not_dvd_small m (2 * m - 4) (by omega) (by omega) (by convert h using 1; ring)
    · exact not_dvd_small m (2 * m + 2) (by omega) (by omega) (by convert h using 1; ring)
    · apply not_dvd_small m (2 * m - 4) (by omega) (by omega)
      have := dvd_sub h (dvd_refl ((4 * m : ℕ) : ℤ))
      convert this using 1; push_cast; ring
    · apply not_dvd_small m (2 * m - 2) (by omega) (by omega)
      have := dvd_sub h (dvd_refl ((4 * m : ℕ) : ℤ))
      convert this using 1; push_cast; ring
  · obtain ⟨j, hj⟩ : ∃ j, 2 * (2 * m / 3) + 2 = j + 2 := ⟨2 * (2 * m / 3), rfl⟩
    have hlt := normCount_family_lt m hm h3
    have hj' := heq j (by omega)
    rw [hj] at hlt ⊢
    rw [lensMult_add_two, lensMult_add_two]
    omega

/-- Concrete instance `p = 1000`: `L(1000,3)`, `L(1000,499)` agree for `k < 334`, differ at
`k = 334` (and `334 = 2⌊1000/6⌋ + 2`). -/
theorem lens_family_1000 :
    ¬ LensEquiv 1000 3 499 ∧ (∀ k < 334, lensMult 1000 3 k = lensMult 1000 499 k) ∧
      lensMult 1000 3 334 ≠ lensMult 1000 499 334 := by
  obtain ⟨_, _, h1, h2, h3⟩ := lens_family_sharp 250 (by norm_num) (by norm_num)
  norm_num at h1 h2 h3
  exact ⟨h1, h2, h3⟩

end APEX.Cosmology.LensSpectrum2

