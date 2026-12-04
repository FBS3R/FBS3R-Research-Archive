import APEX.Archive.W087
import Mathlib.Data.Sym.Card

/-!
# FBS3R-W087#1 — the ansatz `F = f X`: characterisation and the `(m+1)`-dimensional chiral space

Claim: «Converse within the ansatz `fX`; `(m+1)`-dimensional chiral subspace inside the
`(m+1)(m+3)`-dimensional curl eigenspace.»  Model: the left-invariant frame model of
`APEX.Archive.W087` (functions `R = ℂ[z₁,z₂,z̄₁,z̄₂]`, frame `E₁,E₂,E₃`, `X = E₁ + iE₂`).

## Proved (no sorry, standard axioms)
* `ansatz_curl_iff`: for **every** `f ∈ R` and `λ ∈ ℂ`,
  `curl(fX) = λ fX ⟺ V₋ f = 0 ∧ E₃ f = i(λ−2) f`; `ansatz_div`: `div(fX) = 2 V₋ f`;
  `ansatz_null`: `fX·fX = 0`.  So within the ansatz, `fX` is a divergence-free curl eigenfield
  with eigenvalue `m+2` iff `V₋ f = 0` (`f` is CR-holomorphic along `S³`) and `E₃ f = i m f`.
* `ansatz_not_polynomial_converse`: the converse can only hold *on `S³`*: `f = |z|²·p`
  (`p ≠ 0` holomorphic homogeneous of degree `m`) satisfies both conditions, yet `f` is not a
  holomorphic polynomial on `ℂ²` (it agrees with `p` on `S³`).
* `finrank_chiral`: the chiral space `C_m = {p X : p ∈ ℂ[z₁,z₂] homogeneous of degree m}` has
  dimension exactly `m + 1`; `chiral_sub_shell`: every element is a divergence-free null curl
  eigenfield with eigenvalue `m+2`.

## Not proved
* The converse itself (`V₋ f = 0`, `E₃ f = i m f` ⟹ `f|_{S³} = p|_{S³}` for a holomorphic
  homogeneous `p`), neither for smooth `f` (paper) nor for polynomial `f` (would need the
  bidegree decomposition `ker V₋ = ℂ[z₁, z₂, |z|²]`).
* `dim E_{m,+} = (m+1)(m+3)` (catalogued as B9 elsewhere) is not re-proved here.
-/

namespace APEX.Archive.W087c

open APEX.Archive.W087 MvPolynomial
open Complex (I)

lemma E0_eq (f : R) : E 0 f = Vp f + Vm f := by simp [E]
lemma E1_eq (f : R) : E 1 f = C I * (Vp f - Vm f) := by
  simp [E, smul_eq_C_mul]

lemma E_mul_CI (a : Fin 3) (f : R) : E a (f * C I) = C I * E a f := by
  rw [mul_comm, E_C_mul]

/-- **Curl of the ansatz** `fX`, for arbitrary `f`. -/
theorem ansatz_curl_iff (f : R) (l : ℂ) :
    curlFrame (f • Xplus) = l • (f • Xplus) ↔ Vm f = 0 ∧ E 2 f = C (I * (l - 2)) * f := by
  have hI2 := hII
  have hC2 : (C 2 : R) = 2 := map_ofNat C 2
  constructor
  · intro h
    have h0 := congrFun h 0
    have h2 := congrFun h 2
    simp [curlFrame, Xplus, E0_eq, E1_eq, c, smul_eq_C_mul, hC2] at h0 h2
    have hv : 2 * Vm f = 0 := by linear_combination (-(C I)) * h2 + (2 * Vm f) * hI2
    refine ⟨(mul_eq_zero.mp hv).resolve_left two_ne_zero, ?_⟩
    rw [map_mul, map_sub, hC2]
    linear_combination (C I) * h0 + (E 2 f) * hI2
  · rintro ⟨hv, he⟩
    funext k
    fin_cases k <;>
      simp [curlFrame, Xplus, E0_eq, E1_eq, c, smul_eq_C_mul, hv, he, map_mul, map_sub,
        hC2] <;>
      first | linear_combination ((2 - C l) * f) * hI2 | ring

theorem ansatz_div (f : R) : divFrame (f • Xplus) = 2 * Vm f := by
  simp [divFrame, Xplus, Fin.sum_univ_three, E0_eq, E1_eq]
  linear_combination (Vp f - Vm f) * hII

theorem ansatz_null (f : R) : dotFrame (f • Xplus) (f • Xplus) = 0 := by
  simp [dotFrame, Xplus, Fin.sum_univ_three]
  linear_combination (f * f) * hII

lemma pderiv2_lift (p : MvPolynomial (Fin 2) ℂ) : pderiv 2 (lift p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [lift]
  | add p q hp hq => rw [lift, map_add, map_add]; rw [lift] at hp hq; rw [hp, hq, add_zero]
  | mul_X p j h =>
    rw [lift] at h ⊢
    rw [map_mul, Derivation.leibniz, h, rename_X]
    fin_cases j <;> simp [pderiv_X]

lemma lift_injective : Function.Injective lift :=
  MvPolynomial.rename_injective _ (by intro i j h; fin_cases i <;> fin_cases j <;> simp_all)

/-- The polynomial-level converse fails: `f = |z|² p` satisfies the eigen-conditions but is not
a holomorphic polynomial (it coincides with `p` only on `S³`). -/
theorem ansatz_not_polynomial_converse (p : MvPolynomial (Fin 2) ℂ) (hp0 : p ≠ 0) {m : ℕ}
    (hp : p.IsHomogeneous m) :
    curlFrame ((normSq * lift p) • Xplus) = ((m : ℂ) + 2) • ((normSq * lift p) • Xplus) ∧
    ∀ q : MvPolynomial (Fin 2) ℂ, normSq * lift p ≠ lift q := by
  have hN : Vm normSq = 0 := by simp [normSq, Vm, Derivation.leibniz]; ring
  have hN3 : E 2 normSq = 0 := frame_tangent 2
  refine ⟨?_, ?_⟩
  · rw [ansatz_curl_iff]
    refine ⟨by rw [Derivation.leibniz, hN, Vm_lift]; simp, ?_⟩
    rw [Derivation.leibniz, hN3, E2_lift_hom p hp]
    simp [smul_eq_mul]; ring
  · intro q hq
    have h := congrArg (pderiv 2) hq
    rw [pderiv2_lift, Derivation.leibniz, pderiv2_lift] at h
    simp [normSq, pderiv_X] at h
    exact hp0 (lift_injective (by rw [h, lift, map_zero]))

/-- `p ↦ p X` as a linear map. -/
noncomputable def chiralMap : MvPolynomial (Fin 2) ℂ →ₗ[ℂ] VF where
  toFun p := lift p • Xplus
  map_add' p q := by simp [lift, add_smul]
  map_smul' a p := by
    funext k; simp [lift, smul_eq_C_mul, mul_assoc]

lemma chiralMap_injective : Function.Injective chiralMap := by
  intro p q h
  have := congrFun h 0
  simp [chiralMap, Xplus] at this
  exact lift_injective this

/-- The chiral subspace `C_m = {p X : p homogeneous of degree m}`. -/
noncomputable def chiral (m : ℕ) : Submodule ℂ VF :=
  (homogeneousSubmodule (Fin 2) ℂ m).map chiralMap

/-- `dim {binary forms of degree m} = m + 1`. -/
theorem finrank_binaryForms (m : ℕ) :
    Module.finrank ℂ (homogeneousSubmodule (Fin 2) ℂ m) = m + 1 := by
  classical
  let S : Set (Fin 2 →₀ ℕ) := {d | d.degree = m}
  let e : S ≃ Sym (Fin 2) m :=
    (Equiv.subtypeEquivRight fun d => by
      simp [S, Finsupp.degree_eq_sum, Finsupp.sum_fintype]).trans (Sym.equivNatSum (Fin 2) m).symm
  rw [(LinearEquiv.ofEq _ _ (homogeneousSubmodule_eq_finsupp_supported (Fin 2) ℂ m)).finrank_eq,
    (AddMonoidAlgebra.supportedEquivFinsupp (R := ℂ) S).finrank_eq,
    (Finsupp.domLCongr (M := ℂ) (R := ℂ) e).finrank_eq, Module.finrank_finsupp_self,
    Sym.card_sym_eq_choose, Fintype.card_fin, show 2 + m - 1 = m + 1 by omega,
    Nat.choose_succ_self_right]

/-- **The chiral subspace has dimension `m + 1`.** -/
theorem finrank_chiral (m : ℕ) : Module.finrank ℂ (chiral m) = m + 1 := by
  rw [chiral, ← (Submodule.equivMapOfInjective _ chiralMap_injective _).finrank_eq,
    finrank_binaryForms]

/-- Every element of `C_m` is a divergence-free null curl eigenfield, eigenvalue `m + 2`. -/
theorem chiral_sub_shell (m : ℕ) (F : VF) (hF : F ∈ chiral m) :
    curlFrame F = ((m : ℂ) + 2) • F ∧ divFrame F = 0 ∧ dotFrame F F = 0 := by
  obtain ⟨p, hp, rfl⟩ := hF
  exact holomorphic_beltrami p hp

end APEX.Archive.W087c

