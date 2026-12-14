import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Spherical space forms: even dimensions versus lens spaces (APEX-TOP-5)

**Status: KNOWN_RESULT (Hopf 1926; Seifert–Threlfall 1930s; Wolf, *Spaces of Constant Curvature*,
Ch. 5–7), formalized for the linear-algebra layer.**

A closed manifold of constant positive curvature is `Sⁿ/G` with `G` a finite group of orthogonal
matrices acting freely on the unit sphere. In this module the action is linear and *freeness* is the
algebraic condition "no non-identity element has a non-zero fixed vector".

## Main results
* `fixed_vector_of_det_one`: an orthogonal `n × n` real matrix with `n` odd and `det = 1` has a
  non-zero fixed vector.
* `even_sphere_free_unique` / `even_sphere_card_le_two`: if a group of orthogonal matrices of odd size
  `n = 2k+1` acts freely on `S^{2k}`, it has at most one non-identity element, so `|G| ≤ 2`.
  Hence the only spherical space forms of even dimension are `S^{2k}` and `ℝP^{2k}`
  (`antipodal_free` realizes the second one).
* `lens_free_iff`: for a primitive `p`-th root of unity `ζ` in any field and `q : ℕ`, the
  `ℤ/p`-action `(z, w) ↦ (ζᵏ z, ζ^{kq} w)` on `K²` is free away from the origin iff `gcd(p, q) = 1`.
  Over `ℂ` (with `ζ = e^{2πi/p}`, `lens_complex`) this is the free action defining the lens space
  `L(p, q) = S³/ℤₚ`; so odd-dimensional spheres admit free actions of cyclic groups of **every** order,
  in sharp contrast with even dimensions.

Physics reading (not formalized): for a closed spatial universe of positive curvature (`k = +1` FLRW)
the spatial topology is one of the spherical space forms. In 2 spatial dimensions (2+1 gravity) only
`S²` and `ℝP²` occur; in 3 spatial dimensions infinitely many (lens spaces, Poincaré dodecahedral
space, …) do, and observation must choose among them. Not formalized: the binary polyhedral groups,
the full Seifert–Threlfall list, and the homeomorphism classification of lens spaces.
-/

namespace APEX.Topology.SphericalForms

open Matrix

variable {n : ℕ}

/-- An orthogonal matrix of odd size with determinant `1` fixes a non-zero vector. -/
theorem fixed_vector_of_det_one (hn : Odd n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : Aᵀ * A = 1) (hdet : A.det = 1) : ∃ x : Fin n → ℝ, x ≠ 0 ∧ A *ᵥ x = x := by
  have hA' : A * Aᵀ = 1 := mul_eq_one_comm.mp hA
  have hfac : A - 1 = A * (1 - Aᵀ) := by rw [mul_sub, mul_one, hA']
  have hdet0 : (A - 1).det = 0 := by
    have h1 : (A - 1).det = (1 - A).det := by
      rw [hfac, det_mul, hdet, one_mul, ← det_transpose, transpose_sub, transpose_one,
        transpose_transpose]
    have h2 : (1 - A).det = -(A - 1).det := by
      rw [← neg_sub, det_neg, Fintype.card_fin, hn.neg_one_pow]; ring
    linarith
  obtain ⟨v, hv, hAv⟩ := (exists_mulVec_eq_zero_iff (M := A - 1)).mpr hdet0
  refine ⟨v, hv, ?_⟩
  rw [sub_mulVec, one_mulVec, sub_eq_zero] at hAv
  exact hAv

theorem det_sq_of_orth (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ * A = 1) : A.det ^ 2 = 1 := by
  have := congrArg det hA
  rw [det_mul, det_transpose, det_one] at this
  rw [sq]; exact this

/-- Free orthogonal actions: every element is orthogonal, and only the identity fixes a non-zero
vector. -/
structure FreeOrth (G : Subgroup (Matrix (Fin n) (Fin n) ℝ)ˣ) : Prop where
  orth : ∀ g ∈ G, (g : Matrix (Fin n) (Fin n) ℝ)ᵀ * g = 1
  free : ∀ g ∈ G, ∀ x : Fin n → ℝ, x ≠ 0 → (g : Matrix (Fin n) (Fin n) ℝ) *ᵥ x = x → g = 1

theorem det_eq_one_imp (hn : Odd n) {G : Subgroup (Matrix (Fin n) (Fin n) ℝ)ˣ} (hG : FreeOrth G)
    {g} (hg : g ∈ G) (hd : (g : Matrix (Fin n) (Fin n) ℝ).det = 1) : g = 1 := by
  obtain ⟨x, hx, hfix⟩ := fixed_vector_of_det_one hn _ (hG.orth g hg) hd
  exact hG.free g hg x hx hfix

/-- In even sphere dimension (`n` odd) a free orthogonal group has at most one non-identity element. -/
theorem even_sphere_free_unique (hn : Odd n) {G : Subgroup (Matrix (Fin n) (Fin n) ℝ)ˣ}
    (hG : FreeOrth G) {g h} (hg : g ∈ G) (hh : h ∈ G) (hg1 : g ≠ 1) (hh1 : h ≠ 1) : g = h := by
  have dneg : ∀ k ∈ G, k ≠ 1 → (k : Matrix (Fin n) (Fin n) ℝ).det = -1 := by
    intro k hk hk1
    have hsq := det_sq_of_orth _ (hG.orth k hk)
    have : ((k : Matrix (Fin n) (Fin n) ℝ).det - 1) * ((k : Matrix (Fin n) (Fin n) ℝ).det + 1) = 0 := by
      linear_combination hsq
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd (det_eq_one_imp hn hG hk (by linarith)) hk1
    · linarith
  have hm : g⁻¹ * h ∈ G := G.mul_mem (G.inv_mem hg) hh
  have hd : ((g⁻¹ * h : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Matrix (Fin n) (Fin n) ℝ).det = 1 := by
    have e : ((g⁻¹ : (Matrix (Fin n) (Fin n) ℝ)ˣ) : Matrix (Fin n) (Fin n) ℝ).det
        * (g : Matrix (Fin n) (Fin n) ℝ).det = 1 := by
      rw [← det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, det_one]
    rw [Units.val_mul, det_mul, dneg h hh hh1]
    rw [dneg g hg hg1] at e
    linarith
  have := det_eq_one_imp hn hG hm hd
  rw [inv_mul_eq_one] at this
  exact this

/-- Hence `|G| ≤ 2`: the only even-dimensional spherical space forms are `S^{2k}` and `ℝP^{2k}`. -/
theorem even_sphere_card_le_two (hn : Odd n) {G : Subgroup (Matrix (Fin n) (Fin n) ℝ)ˣ}
    (hG : FreeOrth G) : Nat.card G ≤ 2 := by
  classical
  let f : G → Bool := fun g => decide (g = 1)
  have hf : Function.Injective f := by
    intro a b hab
    by_cases ha : a = 1
    · have hb : b = 1 := by simpa [f, ha] using hab
      rw [ha, hb]
    · have hb : b ≠ 1 := by simpa [f, ha] using hab
      apply Subtype.ext
      exact even_sphere_free_unique hn hG a.2 b.2 (fun h => ha (Subtype.ext h))
        (fun h => hb (Subtype.ext h))
  have := Nat.card_le_card_of_injective f hf
  simpa using this

/-- The antipodal map acts freely on every sphere (realizing `ℝPⁿ`). -/
theorem antipodal_free (x : Fin n → ℝ) (hx : x ≠ 0) : (-1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ x ≠ x := by
  intro h
  rw [neg_mulVec, one_mulVec] at h
  apply hx
  funext i
  have := congrFun h i
  simp only [Pi.neg_apply, Pi.zero_apply] at this ⊢
  linarith

/-! ## Lens spaces -/

section Lens

variable {K : Type*} [Field K]

/-- The `ℤ/p`-action defining `L(p,q)`: `k` acts by `(z, w) ↦ (ζᵏ z, ζ^{kq} w)`. -/
def lensAct (ζ : K) (q k : ℕ) (x : K × K) : K × K := (ζ ^ k * x.1, ζ ^ (k * q) * x.2)

/-- Freeness of the lens action iff `gcd(p, q) = 1`. -/
theorem lens_free_iff {ζ : K} {p : ℕ} (hp : 0 < p) (hζ : IsPrimitiveRoot ζ p) (q : ℕ) :
    (∀ k : ℕ, ∀ x : K × K, x ≠ 0 → lensAct ζ q k x = x → p ∣ k) ↔ Nat.Coprime p q := by
  constructor
  · intro H
    by_contra hc
    set d := Nat.gcd p q with hd
    have hd1 : 1 < d := by
      have hd0 : d ≠ 0 := by rw [hd]; exact (Nat.gcd_pos_of_pos_left q hp).ne'
      rcases Nat.lt_or_ge 1 d with h | h
      · exact h
      · exact absurd (by omega : d = 1) hc
    have hdp : d ∣ p := Nat.gcd_dvd_left p q
    have hdq : d ∣ q := Nat.gcd_dvd_right p q
    obtain ⟨k, hk⟩ := hdp
    obtain ⟨r, hr⟩ := hdq
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [h, mul_zero] at hk; omega
      · exact h
    have hkp : k < p := by rw [hk]; nlinarith
    have hfix : lensAct ζ q k ((0 : K), (1 : K)) = ((0 : K), (1 : K)) := by
      unfold lensAct
      have : ζ ^ (k * q) = 1 := by
        rw [hζ.pow_eq_one_iff_dvd, hr]
        exact ⟨r, by rw [hk]; ring⟩
      simp [this]
    have := H k ((0 : K), (1 : K)) (by simp [Prod.ext_iff]) hfix
    exact absurd (Nat.le_of_dvd hk0 this) (by omega)
  · intro hcop k x hx hfix
    unfold lensAct at hfix
    rw [Prod.ext_iff] at hfix
    obtain ⟨h1, h2⟩ := hfix
    by_cases hz : x.1 = 0
    · have hw : x.2 ≠ 0 := by
        intro hw; exact hx (Prod.ext hz hw)
      have : ζ ^ (k * q) = 1 := by
        have : (ζ ^ (k * q) - 1) * x.2 = 0 := by simp only at h2; linear_combination h2
        rcases mul_eq_zero.mp this with h | h
        · exact sub_eq_zero.mp h
        · exact absurd h hw
      rw [hζ.pow_eq_one_iff_dvd] at this
      exact hcop.dvd_of_dvd_mul_right this
    · have : ζ ^ k = 1 := by
        have : (ζ ^ k - 1) * x.1 = 0 := by simp only at h1; linear_combination h1
        rcases mul_eq_zero.mp this with h | h
        · exact sub_eq_zero.mp h
        · exact absurd h hz
      exact (hζ.pow_eq_one_iff_dvd k).mp this

/-- The action factors through `ℤ/p`: `k` and `k + p` act identically. -/
theorem lens_periodic {ζ : K} {p : ℕ} (hζ : IsPrimitiveRoot ζ p) (q k : ℕ) (x : K × K) :
    lensAct ζ q (k + p) x = lensAct ζ q k x := by
  unfold lensAct
  have h1 : ζ ^ p = 1 := hζ.pow_eq_one
  have h2 : ζ ^ ((k + p) * q) = ζ ^ (k * q) := by
    rw [add_mul, pow_add, pow_mul ζ p q, h1, one_pow, mul_one]
  rw [pow_add, h1, mul_one, h2]

end Lens

/-- Over `ℂ`, with `ζ = e^{2πi/p}`: the action defining `L(p,q)` is free iff `gcd(p,q) = 1`; in
particular `L(p,1)` exists for every `p ≥ 1`. -/
theorem lens_complex {p : ℕ} (hp : 0 < p) (q : ℕ) :
    (∀ k : ℕ, ∀ x : ℂ × ℂ, x ≠ 0 →
      lensAct (Complex.exp (2 * Real.pi * Complex.I / p)) q k x = x → p ∣ k) ↔ Nat.Coprime p q :=
  lens_free_iff hp (Complex.isPrimitiveRoot_exp p hp.ne') q

end APEX.Topology.SphericalForms
