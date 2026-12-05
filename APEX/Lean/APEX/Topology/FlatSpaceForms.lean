import APEX.Topology.Crystallographic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Explicit models of the orientable "twisted torus" universes E1–E5 (APEX-TOP-3)

**Status: KNOWN_RESULT (Hantzsche–Wendt 1935; Wolf, *Spaces of Constant Curvature*, §3.5),
formalized here as a uniform construction.**

Fix `n ∈ {1,2,3,4,6}` and `R ∈ GL(2, ℤ)` with `R ^ n = 1`. In lattice coordinates
`(u, z) ∈ ℝ² × ℝ` let `Γ = { g_{k,v} : k ∈ ℤ, v ∈ ℤ² }` with

  `g_{k,v} (u, z) = (R^k u + v, z + k/n)`,

a screw motion by `1/n` of a turn along `z` composed with lattice translations. Then
`ℝ³/Γ` is the 3-torus `E1` (`n = 1`), the half-turn space `E2` (`n = 2`), the quarter-turn space
`E3` (`n = 4`), the third-turn space `E4` (`n = 3`) and the sixth-turn space `E5` (`n = 6`).
(`E6`, Hantzsche–Wendt, is not of this form and is not treated.)

## Main results (for arbitrary `R` with `R ^ n = 1`, `n > 0`)
* `act_comp`: `g_{k,v} ∘ g_{l,w} = g_{k+l, R^k w + v}` — `Γ` is closed under composition.
* `act_free`: `g_{k,v} p = p ⇒ k = 0 ∧ v = 0` — the action is free (the quotient is a manifold).
* `exists_rep`: every point has a representative in `D = [0,1)² × [0, 1/n)`;
  `rep_unique`: two points of `D` related by `Γ` are equal (`k = 0, v = 0`).
  So `D` is a strict fundamental domain, of lattice volume `1/n`.
* `E1_cond … E5_cond`: the five generators satisfy `R ^ n = 1`;
  `E_square_isometry`, `E_hex_isometry`: they preserve the square Gram matrix (E1–E3) resp. the
  hexagonal Gram matrix `!![2,-1;-1,2]` (E4, E5), so `Γ` acts by Euclidean isometries for the
  corresponding lattice metric.

What this does **not** say: that the physical Universe is one of these spaces (OPEN; CMB matched
circle searches give only lower bounds on the size of `D`).
-/

namespace APEX.Topology.FlatSpaceForms

open Matrix

abbrev M2 := Matrix (Fin 2) (Fin 2) ℤ
abbrev Pt := (Fin 2 → ℝ) × ℝ

variable (R : M2) (n : ℕ)

/-- Exponent of the rotation part: `k mod n` as a natural number. -/
def e (k : ℤ) : ℕ := (k % (n : ℤ)).toNat

/-- Integer rotation part `R^(k mod n)`. -/
def rotZ (k : ℤ) : M2 := R ^ e n k

/-- The deck transformation `g_{k,v}`. -/
noncomputable def act (k : ℤ) (v : Fin 2 → ℤ) (p : Pt) : Pt :=
  ((rotZ R n k).map (Int.cast : ℤ → ℝ) *ᵥ p.1 + (fun i => (v i : ℝ)), p.2 + (k : ℝ) / n)

theorem e_zero : e n 0 = 0 := by simp [e]

theorem pow_eq_pow_mod {M : M2} (hM : M ^ n = 1) (x : ℕ) : M ^ x = M ^ (x % n) := by
  conv_lhs => rw [← Nat.div_add_mod x n, pow_add, pow_mul, hM, one_pow, one_mul]

theorem rotZ_add (hn : 0 < n) (hR : R ^ n = 1) (k l : ℤ) :
    rotZ R n k * rotZ R n l = rotZ R n (k + l) := by
  unfold rotZ
  rw [← pow_add, pow_eq_pow_mod n hR (e n k + e n l)]
  congr 1
  have hn' : (n : ℤ) ≠ 0 := by exact_mod_cast hn.ne'
  have h1 : ((e n k : ℕ) : ℤ) = k % n := Int.toNat_of_nonneg (Int.emod_nonneg _ hn')
  have h2 : ((e n l : ℕ) : ℤ) = l % n := Int.toNat_of_nonneg (Int.emod_nonneg _ hn')
  have h3 : ((e n (k + l) : ℕ) : ℤ) = (k + l) % n := Int.toNat_of_nonneg (Int.emod_nonneg _ hn')
  rw [← Int.ofNat_inj]
  push_cast
  rw [h1, h2, h3, ← Int.add_emod]

theorem cast_mulVec (M : M2) (w : Fin 2 → ℤ) :
    M.map (Int.cast : ℤ → ℝ) *ᵥ (fun i => (w i : ℝ)) = fun i => ((M *ᵥ w) i : ℝ) := by
  funext i
  have := (RingHom.map_mulVec (Int.castRingHom ℝ) M w i).symm
  simpa [Function.comp_def] using this

theorem map_cast_mul (M N : M2) :
    M.map (Int.cast : ℤ → ℝ) * N.map Int.cast = (M * N).map Int.cast := by
  ext i j; simp [Matrix.mul_apply]

/-- **Group law.** `g_{k,v} ∘ g_{l,w} = g_{k+l, R^k w + v}`. -/
theorem act_comp (hn : 0 < n) (hR : R ^ n = 1) (k l : ℤ) (v w : Fin 2 → ℤ) (p : Pt) :
    act R n k v (act R n l w p) = act R n (k + l) (rotZ R n k *ᵥ w + v) p := by
  unfold act
  ext i
  · simp only [Prod.fst]
    rw [mulVec_add, mulVec_mulVec, map_cast_mul, rotZ_add R n hn hR, cast_mulVec]
    simp only [Pi.add_apply, Int.cast_add]
    ring
  · simp only [Prod.snd]; push_cast; ring

/-- **Freeness.** No non-trivial element of `Γ` has a fixed point. -/
theorem act_free (hn : 0 < n) (k : ℤ) (v : Fin 2 → ℤ) (p : Pt) (h : act R n k v p = p) :
    k = 0 ∧ v = 0 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h2 := congrArg Prod.snd h
  simp only [act] at h2
  have hk : (k : ℝ) / n = 0 := by linarith
  have hk0 : k = 0 := by
    rcases div_eq_zero_iff.mp hk with h | h
    · exact_mod_cast h
    · exact absurd h hn'
  subst hk0
  refine ⟨rfl, ?_⟩
  have h1 := congrArg Prod.fst h
  simp only [act, rotZ, e_zero, pow_zero, Matrix.map_one Int.cast Int.cast_zero Int.cast_one,
    one_mulVec] at h1
  funext i
  have := congrFun h1 i
  simp only [Pi.add_apply] at this
  have : (v i : ℝ) = 0 := by linarith
  exact_mod_cast this

/-- Fundamental domain `D = [0,1)² × [0, 1/n)`. -/
def D (p : Pt) : Prop := (∀ i, 0 ≤ p.1 i ∧ p.1 i < 1) ∧ 0 ≤ p.2 ∧ p.2 < 1 / n

/-- **Every point has a representative in `D`.** -/
theorem exists_rep (hn : 0 < n) (p : Pt) : ∃ k v, D n (act R n k v p) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set k : ℤ := -⌊(n : ℝ) * p.2⌋
  set u := (rotZ R n k).map (Int.cast : ℤ → ℝ) *ᵥ p.1
  refine ⟨k, fun i => -⌊u i⌋, fun i => ?_, ?_, ?_⟩
  · simp only [act, Pi.add_apply, Int.cast_neg]
    constructor
    · linarith [Int.floor_le (u i)]
    · linarith [Int.lt_floor_add_one (u i)]
  · have hz : p.2 + ((k : ℤ) : ℝ) / n = ((n : ℝ) * p.2 - ⌊(n : ℝ) * p.2⌋) / n := by
      simp only [k, Int.cast_neg]; field_simp; ring
    simp only [act]; rw [hz]
    exact div_nonneg (by linarith [Int.floor_le ((n : ℝ) * p.2)]) hn'.le
  · have hz : p.2 + ((k : ℤ) : ℝ) / n = ((n : ℝ) * p.2 - ⌊(n : ℝ) * p.2⌋) / n := by
      simp only [k, Int.cast_neg]; field_simp; ring
    simp only [act]; rw [hz]
    exact div_lt_div_of_pos_right (by linarith [Int.lt_floor_add_one ((n : ℝ) * p.2)]) hn'

/-- **Uniqueness of the representative.** -/
theorem rep_unique (hn : 0 < n) (k : ℤ) (v : Fin 2 → ℤ) (p : Pt) (hp : D n p)
    (hq : D n (act R n k v p)) : k = 0 ∧ v = 0 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨_, hz0, hz1⟩ := hp
  obtain ⟨hu', hz0', hz1'⟩ := hq
  simp only [act] at hz0' hz1' hu'
  have hk1 : (k : ℝ) < 1 := by
    have : (k : ℝ) / n < 1 / n := by linarith
    exact (div_lt_div_iff_of_pos_right hn').mp this
  have hk2 : (-1 : ℝ) < k := by
    have : (-1 : ℝ) / n < k / n := by rw [neg_div]; linarith
    exact (div_lt_div_iff_of_pos_right hn').mp this
  have hk0 : k = 0 := by
    have a : k < 1 := by exact_mod_cast hk1
    have b : -1 < k := by exact_mod_cast hk2
    omega
  subst hk0
  refine ⟨rfl, ?_⟩
  simp only [rotZ, e_zero, pow_zero, Matrix.map_one Int.cast Int.cast_zero Int.cast_one,
    one_mulVec, Pi.add_apply] at hu'
  funext i
  obtain ⟨a1, a2⟩ := hu' i
  obtain ⟨b1, b2⟩ := (‹∀ i, 0 ≤ p.1 i ∧ p.1 i < 1› i)
  have c1 : (v i : ℝ) < 1 := by linarith
  have c2 : (-1 : ℝ) < v i := by linarith
  have d1 : v i < 1 := by exact_mod_cast c1
  have d2 : -1 < v i := by exact_mod_cast c2
  show v i = 0
  omega

/-! ## The five orientable twisted tori -/

open APEX.Topology.Crystallographic in
theorem E_conds :
    (1 : M2) ^ 1 = 1 ∧ (-1 : M2) ^ 2 = 1 ∧ R4 ^ 4 = 1 ∧ R3 ^ 3 = 1 ∧ R6 ^ 6 = 1 :=
  ⟨by simp, order_two_witness.1, order_four_witness.1, order_three_witness.1,
    order_six_witness.1⟩

/-- E1–E3 act by isometries of the square lattice metric. -/
theorem E_square_isometry :
    (-1 : M2)ᵀ * 1 * (-1) = 1 ∧ APEX.Topology.Crystallographic.R4ᵀ * 1 *
      APEX.Topology.Crystallographic.R4 = 1 := by
  refine ⟨by simp, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [APEX.Topology.Crystallographic.R4, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

/-- E4, E5 act by isometries of the hexagonal lattice metric `Q = !![2,-1;-1,2]`. -/
theorem E_hex_isometry :
    APEX.Topology.Crystallographic.R3ᵀ * !![2, -1; -1, 2] * APEX.Topology.Crystallographic.R3 =
      !![2, -1; -1, 2] ∧
    APEX.Topology.Crystallographic.R6ᵀ * !![2, -1; -1, 2] * APEX.Topology.Crystallographic.R6 =
      !![2, -1; -1, 2] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [APEX.Topology.Crystallographic.R3, APEX.Topology.Crystallographic.R6, Matrix.mul_apply,
      Fin.sum_univ_two]

end APEX.Topology.FlatSpaceForms
