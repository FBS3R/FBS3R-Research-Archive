import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.IntervalCases

/-!
# Laplacian multiplicities of 3-dimensional lens spaces (spectral topology certificate)

Lens space `L(p,q) = S³/ℤ_p`, generator `g : (z₁,z₂) ↦ (ζ z₁, ζ^q z₂)`, `ζ = e^{2πi/p}`.
The Laplace eigenvalues of `S³` are `k(k+2)`, eigenspace = `H_k` (harmonic homogeneous polynomials
of degree `k` on `ℝ⁴ = ℂ²`), and the multiplicity of `k(k+2)` on `L(p,q)` is `dim H_k^{ℤ_p}`.

## Model (stated, not proved, here — classical facts)
* `P_k` (all homogeneous polynomials of degree `k` in `z₁, z̄₁, z₂, z̄₂`) has the monomial basis
  `z₁^a z̄₁^b z₂^c z̄₂^d`, `a+b+c+d = k`, and `g` acts on such a monomial by the scalar
  `ζ^{(a-b) + q(c-d)}`; hence `dim P_k^{ℤ_p} = #(monoSet p q k)` (monomials with
  `p ∣ (a-b)+q(c-d)`). This is exact linear algebra (diagonal action on a monomial basis).
* `P_k = H_k ⊕ r² P_{k-2}` (`r² = |z₁|²+|z₂|²`, `g`-invariant), the classical harmonic
  decomposition, so `dim H_k^G = dim P_k^G - dim P_{k-2}^G`. We take this as the definition
  `harmDim p q k` (the only non-formalised input; it is a `G`-equivariant splitting).

## Proved (all `k`, all `p`, all integer `q`)
* `card_monoSet_succ_succ`: `#monoSet(k+2) = #monoSet(k) + #lensSet(k+2)` (weight-preserving
  bijections: multiplication by `z₁z̄₁` and an explicit bijection of the complement).
* `harmDim_eq_lensMult` (closed formula): `harmDim p q k = lensMult p q k :=
  #{(i,j) ∈ [0,k]² : p ∣ (k-i-j) + q(j-i)}` (Ikeda's weight formula, here derived).
* `lensMult_one`: for `p = 1` (the round `S³`) `m_k = (k+1)²`.
* Isometry invariance: `lensMult_congr` (`q ≡ q' mod p`), `lensMult_neg` (`q ↦ -q`),
  `lensMult_inv` (`q q' ≡ 1 mod p`), `lensMult_inv_neg` (`q q' ≡ -1`), combined in
  `lensMult_of_lensEquiv`.
* `fastMult_eq`: kernel-friendly ℕ-recursive evaluator equals `lensMult`; tables `table_12`,
  `table_20` are closed by `decide`, `table_30` by `decide +kernel` (kernel evaluation, no
  `native_decide`).
* `spectral_certificate_12`: for every `1 ≤ p ≤ 12` and `0 ≤ q, r < p` coprime to `p`,
  `(∀ k ≤ 3, m_k(p,q) = m_k(p,r)) ↔ LensEquiv p q r`
  (`r ≡ ±q` or `r q ≡ ±1 mod p`, i.e. `L(p,q) ≅ L(p,r)`), checked by `decide` in the kernel.
* `spectral_certificate_12_sharp`: `K = 3` is minimal: `L(11,2)`, `L(11,3)` are not equivalent
  but have equal `m_0, m_1, m_2`.
* `spectral_certificate_20`: same statement for `1 ≤ p ≤ 20` with `K = 8` (`8` is minimal there:
  `spectral_certificate_20_sharp`, `L(20,3)` vs `L(20,9)` agree up to `k = 7`).
* `spectral_certificate_30`: same statement for `1 ≤ p ≤ 30` with `K = 10` (minimal:
  `spectral_certificate_30_sharp`, `L(28,3)` vs `L(28,13)` agree up to `k = 9`).

Ikeda–Yamamoto (1979) proved that isospectral 3-dimensional lens spaces are isometric for all
`p`; this file is a finite, kernel-checked formalisation of that statement for small `p`, with an
explicit bound on the number of eigenvalues needed. It says nothing about the topology of the
real universe.
-/

open Finset

namespace APEX.Cosmology.LensSpectrum

/-- `omega` after beta/projection reduction everywhere. -/
local macro "lomega" : tactic =>
  `(tactic| ((try dsimp only at *); (try simp only [and_true, true_and, or_true, true_or]); (try omega)))

/-! ## Monomial model and the closed formula -/

/-- Monomials `z₁^a z̄₁^b z₂^c z̄₂^d` of degree `n` fixed by `g` (encoded as `(a,b,c,d)`). -/
def monoSet (p : ℕ) (q : ℤ) (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (range (n+1) ×ˢ range (n+1) ×ˢ range (n+1) ×ˢ range (n+1)).filter
    (fun x => x.1 + x.2.1 + x.2.2.1 + x.2.2.2 = n ∧
      (p:ℤ) ∣ ((x.1:ℤ) - x.2.1) + q * ((x.2.2.1:ℤ) - x.2.2.2))

/-- `dim H_k^{ℤ_p} := dim P_k^{ℤ_p} - dim P_{k-2}^{ℤ_p}` (harmonic decomposition). -/
def harmDim (p : ℕ) (q : ℤ) : ℕ → ℕ
  | 0 => (monoSet p q 0).card
  | 1 => (monoSet p q 1).card
  | (k+2) => (monoSet p q (k+2)).card - (monoSet p q k).card

/-- Weight grid `(i,j) ∈ [0,k]²` (torus weight `(k-i-j, j-i)` of `H_k ≅ V_k ⊗ V_k`) fixed by `g`. -/
def lensSet (p : ℕ) (q : ℤ) (k : ℕ) : Finset (ℕ × ℕ) :=
  (range (k+1) ×ˢ range (k+1)).filter
    (fun x => (p:ℤ) ∣ ((k:ℤ) - x.1 - x.2) + q * ((x.2:ℤ) - x.1))

/-- Closed formula for the multiplicity of the eigenvalue `k(k+2)` on `L(p,q)`. -/
def lensMult (p : ℕ) (q : ℤ) (k : ℕ) : ℕ := (lensSet p q k).card

private theorem dvd_lin {p q A B A' B' : ℤ} (h : p ∣ A + q * B) (hA : A' = A) (hB : B' = B) :
    p ∣ A' + q * B' := by
  subst hA; subst hB; exact h

/-- Monomials with `a = 0 ∨ b = 0` are in bijection with the weight grid. -/
theorem card_monoSet_axis (p : ℕ) (q : ℤ) (n : ℕ) :
    ((monoSet p q n).filter (fun x => x.1 = 0 ∨ x.2.1 = 0)).card = lensMult p q n := by
  unfold lensMult
  apply card_nbij'
    (fun x => if x.2.1 = 0 then (x.2.2.2, x.2.2.1) else (x.2.1 + x.2.2.2, x.2.1 + x.2.2.1))
    (fun y => if y.1 + y.2 ≤ n then (n - y.1 - y.2, 0, y.2, y.1)
      else (0, y.1 + y.2 - n, n - y.1, n - y.2))
  · rintro ⟨a, b, c, d⟩ hx
    simp only [mem_coe, monoSet, mem_filter, mem_product, mem_range] at hx
    obtain ⟨⟨⟨ha, hb, hc, hd⟩, hs, hdv⟩, hab⟩ := hx
    dsimp only
    split_ifs with h
    · simp only [mem_coe, lensSet, mem_filter, mem_product, mem_range]
      exact ⟨⟨by lomega, by lomega⟩, dvd_lin hdv (by lomega) (by lomega)⟩
    · simp only [mem_coe, lensSet, mem_filter, mem_product, mem_range]
      exact ⟨⟨by lomega, by lomega⟩, dvd_lin hdv (by lomega) (by lomega)⟩
  · rintro ⟨i, j⟩ hy
    simp only [mem_coe, lensSet, mem_filter, mem_product, mem_range] at hy
    obtain ⟨⟨hi, hj⟩, hdv⟩ := hy
    dsimp only
    split_ifs with h
    · simp only [mem_coe, monoSet, mem_filter, mem_product, mem_range]
      exact ⟨⟨⟨by lomega, by lomega, by lomega, by lomega⟩, by lomega,
        dvd_lin hdv (by lomega) (by lomega)⟩, by lomega⟩
    · simp only [mem_coe, monoSet, mem_filter, mem_product, mem_range]
      exact ⟨⟨⟨by lomega, by lomega, by lomega, by lomega⟩, by lomega,
        dvd_lin hdv (by lomega) (by lomega)⟩, by lomega⟩
  · rintro ⟨a, b, c, d⟩ hx
    simp only [mem_coe, monoSet, mem_filter, mem_product, mem_range] at hx
    dsimp only
    split_ifs <;> simp only [Prod.mk.injEq] <;> lomega
  · rintro ⟨i, j⟩ hy
    simp only [mem_coe, lensSet, mem_filter, mem_product, mem_range] at hy
    dsimp only
    split_ifs <;> simp only [Prod.mk.injEq] <;> lomega

/-- Multiplication by `z₁ z̄₁` identifies `monoSet n` with the monomials of degree `n+2`
having `a ≥ 1` and `b ≥ 1`. -/
theorem card_monoSet_offaxis (p : ℕ) (q : ℤ) (n : ℕ) :
    ((monoSet p q (n+2)).filter (fun x => ¬ (x.1 = 0 ∨ x.2.1 = 0))).card
      = (monoSet p q n).card := by
  apply card_nbij' (fun x => (x.1 - 1, x.2.1 - 1, x.2.2.1, x.2.2.2))
    (fun x => (x.1 + 1, x.2.1 + 1, x.2.2.1, x.2.2.2))
  · rintro ⟨a, b, c, d⟩ hx
    simp only [mem_coe, monoSet, mem_filter, mem_product, mem_range] at hx
    obtain ⟨⟨⟨ha, hb, hc, hd⟩, hs, hdv⟩, hab⟩ := hx
    simp only [mem_coe, monoSet, mem_filter, mem_product, mem_range]
    exact ⟨⟨by lomega, by lomega, by lomega, by lomega⟩, by lomega, dvd_lin hdv (by lomega) (by lomega)⟩
  · rintro ⟨a, b, c, d⟩ hx
    simp only [mem_coe, monoSet, mem_filter, mem_product, mem_range] at hx
    obtain ⟨⟨ha, hb, hc, hd⟩, hs, hdv⟩ := hx
    simp only [mem_coe, monoSet, mem_filter, mem_product, mem_range]
    exact ⟨⟨⟨by lomega, by lomega, by lomega, by lomega⟩, by lomega,
      dvd_lin hdv (by lomega) (by lomega)⟩, by lomega⟩
  · rintro ⟨a, b, c, d⟩ hx
    simp only [mem_coe, monoSet, mem_filter, mem_product, mem_range] at hx
    simp only [Prod.mk.injEq]; lomega
  · rintro ⟨a, b, c, d⟩ _
    simp

/-- `dim P_{n+2}^G = dim P_n^G + #(weight grid)`: the harmonic splitting at the level of
invariant monomial counts. -/
theorem card_monoSet_succ_succ (p : ℕ) (q : ℤ) (n : ℕ) :
    (monoSet p q (n+2)).card = (monoSet p q n).card + lensMult p q (n+2) := by
  rw [← card_filter_add_card_filter_not (s := monoSet p q (n+2))
    (fun x => x.1 = 0 ∨ x.2.1 = 0), card_monoSet_axis, card_monoSet_offaxis, add_comm]

theorem card_monoSet_low (p : ℕ) (q : ℤ) (n : ℕ) (hn : n ≤ 1) :
    (monoSet p q n).card = lensMult p q n := by
  rw [← card_monoSet_axis, filter_true_of_mem]
  rintro ⟨a, b, c, d⟩ hx
  simp only [monoSet, mem_filter, mem_product, mem_range] at hx
  dsimp only
  lomega

/-- **Closed formula.** The `ℤ_p`-invariant harmonic dimension equals the weight-grid count. -/
theorem harmDim_eq_lensMult (p : ℕ) (q : ℤ) (k : ℕ) : harmDim p q k = lensMult p q k := by
  match k with
  | 0 => exact card_monoSet_low p q 0 (by lomega)
  | 1 => exact card_monoSet_low p q 1 (by lomega)
  | (k+2) =>
    simp only [harmDim, card_monoSet_succ_succ]
    lomega

/-- Sanity check: on the round sphere (`p = 1`) the multiplicity of `k(k+2)` is `(k+1)²`. -/
theorem lensMult_one (q : ℤ) (k : ℕ) : lensMult 1 q k = (k+1)^2 := by
  unfold lensMult lensSet
  rw [filter_true_of_mem (fun x _ => by simp), card_product, card_range]
  ring

/-! ## Invariance under the isometries `L(p,q) ≅ L(p,-q) ≅ L(p,q⁻¹)` -/

theorem lensMult_congr (p : ℕ) (q q' : ℤ) (h : (p:ℤ) ∣ q - q') (k : ℕ) :
    lensMult p q k = lensMult p q' k := by
  unfold lensMult lensSet
  congr 1
  apply filter_congr
  intro x _
  constructor
  · intro hx
    have := dvd_sub hx (dvd_mul_of_dvd_left h ((x.2:ℤ) - x.1))
    convert this using 1; ring
  · intro hx
    have := dvd_add hx (dvd_mul_of_dvd_left h ((x.2:ℤ) - x.1))
    convert this using 1; ring

theorem lensMult_neg (p : ℕ) (q : ℤ) (k : ℕ) : lensMult p (-q) k = lensMult p q k := by
  unfold lensMult
  apply card_nbij' (fun x => (x.2, x.1)) (fun x => (x.2, x.1))
  · rintro ⟨i, j⟩ hx
    simp only [mem_coe, lensSet, mem_filter, mem_product, mem_range] at hx ⊢
    refine ⟨⟨hx.1.2, hx.1.1⟩, ?_⟩
    convert hx.2 using 1; ring
  · rintro ⟨i, j⟩ hx
    simp only [mem_coe, lensSet, mem_filter, mem_product, mem_range] at hx ⊢
    refine ⟨⟨hx.1.2, hx.1.1⟩, ?_⟩
    convert hx.2 using 1; ring
  · rintro ⟨i, j⟩ _; rfl
  · rintro ⟨i, j⟩ _; rfl

private theorem inv_maps (p : ℕ) (q q' : ℤ) (h : (p:ℤ) ∣ q * q' - 1) (k i j : ℕ)
    (hx : (i, j) ∈ lensSet p q k) : (i, k - j) ∈ lensSet p q' k := by
  simp only [lensSet, mem_filter, mem_product, mem_range] at hx ⊢
  obtain ⟨⟨hi, hj⟩, hdv⟩ := hx
  refine ⟨⟨hi, by lomega⟩, ?_⟩
  have e : ((k:ℤ) - i - ((k - j : ℕ):ℤ)) + q' * (((k - j : ℕ):ℤ) - i)
      = q' * (((k:ℤ) - i - j) + q * ((j:ℤ) - i)) - (q * q' - 1) * ((j:ℤ) - i) := by
    push_cast [Nat.cast_sub (show j ≤ k by lomega)]
    ring
  rw [e]
  exact dvd_sub (dvd_mul_of_dvd_right hdv _) (dvd_mul_of_dvd_left h _)

theorem lensMult_inv (p : ℕ) (q q' : ℤ) (h : (p:ℤ) ∣ q * q' - 1) (k : ℕ) :
    lensMult p q k = lensMult p q' k := by
  unfold lensMult
  have h' : (p:ℤ) ∣ q' * q - 1 := by rwa [mul_comm]
  apply card_nbij' (fun x => (x.1, k - x.2)) (fun x => (x.1, k - x.2))
  · rintro ⟨i, j⟩ hx; exact inv_maps p q q' h k i j hx
  · rintro ⟨i, j⟩ hx; exact inv_maps p q' q h' k i j hx
  · rintro ⟨i, j⟩ hx
    simp only [mem_coe, lensSet, mem_filter, mem_product, mem_range] at hx
    dsimp only
    simp only [Prod.mk.injEq]; lomega
  · rintro ⟨i, j⟩ hx
    simp only [mem_coe, lensSet, mem_filter, mem_product, mem_range] at hx
    dsimp only
    simp only [Prod.mk.injEq]; lomega

theorem lensMult_inv_neg (p : ℕ) (q q' : ℤ) (h : (p:ℤ) ∣ q * q' + 1) (k : ℕ) :
    lensMult p q k = lensMult p q' k := by
  rw [← lensMult_neg p q']
  exact lensMult_inv p q (-q') (by convert dvd_neg.mpr h using 1; ring) k

/-- `L(p,q) ≅ L(p,r)` (orientation-preserving or reversing isometry): `r ≡ ±q` or `qr ≡ ±1`. -/
def LensEquiv (p : ℕ) (q r : ℤ) : Prop :=
  (p:ℤ) ∣ r - q ∨ (p:ℤ) ∣ r + q ∨ (p:ℤ) ∣ q * r - 1 ∨ (p:ℤ) ∣ q * r + 1

theorem lensMult_of_lensEquiv (p : ℕ) (q r : ℤ) (h : LensEquiv p q r) (k : ℕ) :
    lensMult p q k = lensMult p r k := by
  rcases h with h | h | h | h
  · exact lensMult_congr p q r (by convert dvd_neg.mpr h using 1; ring) k
  · rw [← lensMult_neg p r]
    exact lensMult_congr p q (-r) (by convert h using 1; ring) k
  · exact lensMult_inv p q r h k
  · exact lensMult_inv_neg p q r h k

/-! ## Kernel-friendly evaluator -/

/-- Natural-number form of the invariance condition (valid for `p ≥ 1`). -/
def condN (p q k i j : ℕ) : Bool := (k + (q + p - 1) * j + (p - 1) * (q + 1) * i) % p == 0

def rowCount (p q k i : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => rowCount p q k i n + if condN p q k i n then 1 else 0

def gridCount (p q k : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => gridCount p q k n + rowCount p q k n (k+1)

def fastMult (p q k : ℕ) : ℕ := gridCount p q k (k+1)

/-- `(p:ℤ) ∣ X ↔ N % p = 0` whenever `N ≡ X` via `N = X + p t`. -/
private theorem dvd_iff_mod (p N : ℕ) (X t : ℤ) (h : (N:ℤ) = X + p * t) :
    (p:ℤ) ∣ X ↔ N % p = 0 := by
  rw [← Nat.dvd_iff_mod_eq_zero, ← Int.natCast_dvd_natCast, h,
    dvd_add_left (dvd_mul_right (p:ℤ) t)]

theorem condN_iff (p q k i j : ℕ) (hp : 1 ≤ p) :
    condN p q k i j = true ↔ (p:ℤ) ∣ ((k:ℤ) - i - j) + (q:ℤ) * ((j:ℤ) - i) := by
  rw [dvd_iff_mod p (k + (q + p - 1) * j + (p - 1) * (q + 1) * i) _ (j + (q+1) * i)]
  · simp [condN]
  · push_cast [Nat.cast_sub (show 1 ≤ q + p by lomega), Nat.cast_sub hp]
    ring

theorem rowCount_eq (p q k i n : ℕ) (hp : 1 ≤ p) :
    rowCount p q k i n = ∑ j ∈ range n,
      if (p:ℤ) ∣ ((k:ℤ) - i - j) + (q:ℤ) * ((j:ℤ) - i) then 1 else 0 := by
  induction n with
  | zero => simp [rowCount]
  | succ n ih =>
    rw [rowCount, ih, sum_range_succ]
    congr 1
    by_cases h : condN p q k i n = true
    · rw [if_pos h, if_pos ((condN_iff p q k i n hp).1 h)]
    · rw [if_neg h, if_neg (fun h' => h ((condN_iff p q k i n hp).2 h'))]

theorem fastMult_eq (p q k : ℕ) (hp : 1 ≤ p) : fastMult p q k = lensMult p (q:ℤ) k := by
  unfold fastMult lensMult lensSet
  rw [card_filter, sum_product]
  have : ∀ n, gridCount p q k n = ∑ i ∈ range n, ∑ j ∈ range (k+1),
      if (p:ℤ) ∣ ((k:ℤ) - i - j) + (q:ℤ) * ((j:ℤ) - i) then 1 else 0 := by
    intro n
    induction n with
    | zero => simp [gridCount]
    | succ n ih => rw [gridCount, ih, sum_range_succ, rowCount_eq p q k n (k+1) hp]
  exact this (k+1)

/-- Decidable ℕ form of `LensEquiv` for `0 ≤ q, r < p`. -/
def equivN (p q r : ℕ) : Bool :=
  (r + p - q) % p == 0 || (r + q) % p == 0 || (q * r + p - 1) % p == 0 || (q * r + 1) % p == 0

theorem equivN_iff (p q r : ℕ) (hq : q < p) :
    equivN p q r = true ↔ LensEquiv p q r := by
  unfold LensEquiv
  rw [dvd_iff_mod p (r + p - q) _ 1 (by push_cast [Nat.cast_sub (show q ≤ r + p by lomega)]; ring),
    dvd_iff_mod p (r + q) _ 0 (by push_cast; ring),
    dvd_iff_mod p (q * r + p - 1) _ 1
      (by push_cast [Nat.cast_sub (show 1 ≤ q * r + p by lomega)]; ring),
    dvd_iff_mod p (q * r + 1) _ 0 (by push_cast; ring)]
  simp [equivN, or_assoc]

/-! ## Finite spectral certificates (kernel `decide`) -/

/-- Boolean check of one pair: coprime and equal `m_0..m_K` ⟹ equivalent. -/
def okPair (p q r K : ℕ) : Bool :=
  !(Nat.gcd q p == 1 && Nat.gcd r p == 1 &&
      (List.range (K+1)).all (fun k => fastMult p q k == fastMult p r k)) || equivN p q r

/-- Boolean check over all `p ≤ P`, `q, r < p`. -/
def checkAll (P K : ℕ) : Bool :=
  (List.range (P+1)).all fun p => (List.range p).all fun q => (List.range p).all fun r =>
    okPair p q r K

theorem of_checkAll (P K : ℕ) (hc : checkAll P K = true) (p q r : ℕ) (hp : p ≤ P) (hq : q < p)
    (hr : r < p) (hqc : Nat.gcd q p = 1) (hrc : Nat.gcd r p = 1)
    (hk : ∀ k ≤ K, fastMult p q k = fastMult p r k) : equivN p q r = true := by
  simp only [checkAll, List.all_eq_true, List.mem_range] at hc
  have h := hc p (by lomega) q hq r hr
  have hall : (List.range (K+1)).all (fun k => fastMult p q k == fastMult p r k) = true := by
    simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
    intro k hk'; exact hk k (by lomega)
  simpa [okPair, hqc, hrc, hall] using h

theorem table_12 : checkAll 12 3 = true := by decide

theorem table_20 : checkAll 20 8 = true := by decide

theorem table_30 : checkAll 30 10 = true := by decide +kernel

/-- Generic transfer from a decided table to the statement about `lensMult`. -/
private theorem certificate_of_table (P K : ℕ) (T : checkAll P K = true)
    (p q r : ℕ) (hp1 : 1 ≤ p) (hpP : p ≤ P) (hq : q < p) (hr : r < p)
    (hqc : Nat.Coprime q p) (hrc : Nat.Coprime r p) :
    (∀ k ≤ K, lensMult p q k = lensMult p r k) ↔ LensEquiv p q r := by
  constructor
  · intro h
    rw [← equivN_iff p q r hq]
    refine of_checkAll P K T p q r hpP hq hr hqc hrc (fun k hk => ?_)
    rw [fastMult_eq p q k hp1, fastMult_eq p r k hp1]
    exact h k hk
  · intro h k _
    exact lensMult_of_lensEquiv p q r h k

/-- **Spectral certificate, `p ≤ 12`.** For lens spaces `L(p,q)`, `L(p,r)` with `1 ≤ p ≤ 12`,
the first four eigenvalue multiplicities `m_0,…,m_3` agree iff the spaces are isometric
(`r ≡ ±q` or `qr ≡ ±1 mod p`). -/
theorem spectral_certificate_12 (p q r : ℕ) (hp1 : 1 ≤ p) (hpP : p ≤ 12) (hq : q < p)
    (hr : r < p) (hqc : Nat.Coprime q p) (hrc : Nat.Coprime r p) :
    (∀ k ≤ 3, lensMult p q k = lensMult p r k) ↔ LensEquiv p q r :=
  certificate_of_table 12 3 table_12 p q r hp1 hpP hq hr hqc hrc

/-- `K = 3` is sharp for `p ≤ 12`: `L(11,2)` and `L(11,3)` are not isometric but have the same
`m_0, m_1, m_2`. -/
theorem spectral_certificate_12_sharp :
    ¬ LensEquiv 11 2 3 ∧ (∀ k ≤ 2, lensMult 11 2 k = lensMult 11 3 k) ∧
      lensMult 11 2 3 ≠ lensMult 11 3 3 := by
  have e : ∀ k, lensMult 11 2 k = fastMult 11 2 k ∧ lensMult 11 3 k = fastMult 11 3 k :=
    fun k => ⟨(fastMult_eq 11 2 k (by lomega)).symm, (fastMult_eq 11 3 k (by lomega)).symm⟩
  refine ⟨?_, fun k hk => ?_, ?_⟩
  · intro h
    have h' := (equivN_iff 11 2 3 (by lomega)).2 (by exact_mod_cast h)
    exact absurd h' (by decide)
  · rw [(e k).1, (e k).2]
    interval_cases k <;> decide
  · rw [(e 3).1, (e 3).2]; decide

/-- **Spectral certificate, `p ≤ 20`**, with `K = 8` eigenvalue multiplicities. -/
theorem spectral_certificate_20 (p q r : ℕ) (hp1 : 1 ≤ p) (hpP : p ≤ 20) (hq : q < p)
    (hr : r < p) (hqc : Nat.Coprime q p) (hrc : Nat.Coprime r p) :
    (∀ k ≤ 8, lensMult p q k = lensMult p r k) ↔ LensEquiv p q r :=
  certificate_of_table 20 8 table_20 p q r hp1 hpP hq hr hqc hrc

/-- `K = 8` is sharp for `p ≤ 20`: `L(20,3)`, `L(20,9)` are not isometric, agree for `k ≤ 7`. -/
theorem spectral_certificate_20_sharp :
    ¬ LensEquiv 20 3 9 ∧ (∀ k ≤ 7, lensMult 20 3 k = lensMult 20 9 k) ∧
      lensMult 20 3 8 ≠ lensMult 20 9 8 := by
  have e : ∀ k, lensMult 20 3 k = fastMult 20 3 k ∧ lensMult 20 9 k = fastMult 20 9 k :=
    fun k => ⟨(fastMult_eq 20 3 k (by lomega)).symm, (fastMult_eq 20 9 k (by lomega)).symm⟩
  refine ⟨?_, fun k hk => ?_, ?_⟩
  · intro h
    have h' := (equivN_iff 20 3 9 (by lomega)).2 (by exact_mod_cast h)
    exact absurd h' (by decide)
  · rw [(e k).1, (e k).2]
    interval_cases k <;> decide
  · rw [(e 8).1, (e 8).2]; decide

/-- **Spectral certificate, `p ≤ 30`**, with `K = 10` eigenvalue multiplicities. -/
theorem spectral_certificate_30 (p q r : ℕ) (hp1 : 1 ≤ p) (hpP : p ≤ 30) (hq : q < p)
    (hr : r < p) (hqc : Nat.Coprime q p) (hrc : Nat.Coprime r p) :
    (∀ k ≤ 10, lensMult p q k = lensMult p r k) ↔ LensEquiv p q r :=
  certificate_of_table 30 10 table_30 p q r hp1 hpP hq hr hqc hrc

/-- `K = 10` is sharp for `p ≤ 30`: `L(28,3)`, `L(28,13)` are not isometric, agree for `k ≤ 9`. -/
theorem spectral_certificate_30_sharp :
    ¬ LensEquiv 28 3 13 ∧ (∀ k ≤ 9, lensMult 28 3 k = lensMult 28 13 k) ∧
      lensMult 28 3 10 ≠ lensMult 28 13 10 := by
  have e : ∀ k, lensMult 28 3 k = fastMult 28 3 k ∧ lensMult 28 13 k = fastMult 28 13 k :=
    fun k => ⟨(fastMult_eq 28 3 k (by lomega)).symm, (fastMult_eq 28 13 k (by lomega)).symm⟩
  refine ⟨?_, fun k hk => ?_, ?_⟩
  · intro h
    have h' := (equivN_iff 28 3 13 (by lomega)).2 (by exact_mod_cast h)
    exact absurd h' (by decide)
  · rw [(e k).1, (e k).2]
    interval_cases k <;> decide
  · rw [(e 10).1, (e 10).2]; decide

end APEX.Cosmology.LensSpectrum

