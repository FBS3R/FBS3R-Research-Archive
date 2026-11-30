import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import APEX.S3.Sphere

/-!
# FBS3R-W087#0: holomorphic Hopf–Beltrami Maxwell modes on `S³` (left-invariant frame model)

Audit claim `FBS3R-W087#0`: «Для однородного голоморфного `p(z₁,z₂)` степени `m` поле `F₀ = pX`:
`curl F₀ = (m+2)F₀`, `div F₀ = 0`, `F₀·F₀ = 0` ⇒ точное решение Максвелла.»

## The model (stated precisely)

* Functions: `R = ℂ[z₁, z₂, z̄₁, z̄₂]` (`MvPolynomial (Fin 4) ℂ`, variables `0 = z₁`, `1 = z₂`,
  `2 = z̄₁`, `3 = z̄₂`); a real polynomial function on `ℝ⁴ = ℂ²` is written in `z, z̄`, and
  `∂/∂z, ∂/∂z̄` are the formal (Wirtinger) partial derivatives.  The identities below hold in `R`
  itself, hence on every sphere `|z₁|²+|z₂|² = r²`, in particular on `S³`.
* Frame: the three complex derivations (vector fields)
  `V₊ = z̄₂∂_{z₁} − z̄₁∂_{z₂}`, `V₋ = z₂∂_{z̄₁} − z₁∂_{z̄₂}`,
  `E₃ = i(z₁∂_{z₁} + z₂∂_{z₂} − z̄₁∂_{z̄₁} − z̄₂∂_{z̄₂})` (the Hopf field, generator of
  `z ↦ e^{it}z`), `E₁ = V₊ + V₋`, `E₂ = i(V₊ − V₋)`.  These are the generators of the
  `SU(2)`-action on `S³`; at `(1,0)` they are `−∂_{x₂}, −∂_{y₂}, ∂_{y₁}` (orthonormal, and
  orthonormal everywhere by `SU(2)`-invariance — this geometric remark is *not* formalised).
  Formalised: each `E_a` is tangent to the spheres (`frame_tangent : E_a(|z|²) = 0`) and the
  structure equations `[E₁,E₂] = c E₃`, `[E₂,E₃] = c E₁`, `[E₃,E₁] = c E₂` with `c = −2`
  (`bracket_12`, `bracket_23`, `bracket_31`, as identities of derivations on `R`).
* Vector fields: `F = Σ f_a E_a` with `f : Fin 3 → R`.  Using the orthonormal frame and the
  Cartan formula `dθᵏ = −c Σ_{i<j} ε_{ijk} θⁱ∧θʲ` (orientation `θ¹∧θ²∧θ³`):
  `curlFrame F = Σ_k (ε_{ijk} E_i f_j − c f_k) E_k`, `divFrame F = Σ_a E_a f_a` (the `E_a` are
  Killing fields, hence divergence-free), `dotFrame F G = Σ_a f_a g_a` (complex-bilinear).
  The identification of this frame calculus with Riemannian `curl/div` of the round metric is the
  standard Cartan computation recalled above; it is not formalised here (S³ library item 19).
* The field `X = E₁ + iE₂` (`Xplus = ![1, i, 0]`; note `X = 2V₋`), and for a holomorphic
  `p ∈ ℂ[z₁,z₂]` the function `p` on `ℂ²` is `lift p = rename ![0,1] p ∈ R`.

## Proved (no `sorry`)
* `holomorphic_beltrami`: if `p` is homogeneous of degree `m`, then for `F₀ = p X`:
  `curlFrame F₀ = (m+2) F₀`, `divFrame F₀ = 0`, `dotFrame F₀ F₀ = 0`.  **This is the exact
  `lean_target` of the claim** (with `p • Xplus` read as `lift p • Xplus`).
* `holomorphic_maxwell`: with `ω = m+2` and `𝓕(t) = e^{−iωt} F₀` (Riemann–Silberstein field
  `𝓔 + i𝓑`), for every `t`: `i ∂ₜ𝓕 = curl 𝓕`, `div 𝓕 = 0`, `𝓕·𝓕 = 0`, i.e. the source-free
  Maxwell equations in Riemann–Silberstein form on `ℝ × S³` (null field), where `∂ₜ` is the
  derivative of the scalar time factor (`HasDerivAt`).
* Auxiliary: `Vm_lift : V₋ p = 0` (holomorphic), `E3_lift : E₃ p = i m p` (Euler, homogeneous).
-/

namespace APEX.Archive.W087

open MvPolynomial Complex

/-- Polynomial functions on `ℂ² = ℝ⁴` in the variables `z₁, z₂, z̄₁, z̄₂`. -/
abbrev R := MvPolynomial (Fin 4) ℂ

/-- `V₊ = z̄₂ ∂_{z₁} − z̄₁ ∂_{z₂}`. -/
noncomputable def Vp : Derivation ℂ R R := mkDerivation ℂ ![X 3, -X 2, 0, 0]
/-- `V₋ = z₂ ∂_{z̄₁} − z₁ ∂_{z̄₂}`. -/
noncomputable def Vm : Derivation ℂ R R := mkDerivation ℂ ![0, 0, X 1, -X 0]
/-- Hopf field `E₃ = i(z·∂_z − z̄·∂_z̄)`. -/
noncomputable def V3 : Derivation ℂ R R := mkDerivation ℂ ![C I * X 0, C I * X 1, -(C I * X 2), -(C I * X 3)]

/-- The frame `E₁ = V₊ + V₋`, `E₂ = i(V₊ − V₋)`, `E₃` (indices `0,1,2`). -/
noncomputable def E : Fin 3 → Derivation ℂ R R := ![Vp + Vm, I • (Vp - Vm), V3]

/-- Structure constant: `[E₁,E₂] = c E₃` (cyclically). -/
def c : ℂ := -2

/-- Commutator of two derivations (local copy; `Mathlib.RingTheory.Derivation.Lie` is unbuilt). -/
noncomputable def comm (D₁ D₂ : Derivation ℂ R R) : Derivation ℂ R R :=
  Derivation.mk' ((D₁ : R →ₗ[ℂ] R) ∘ₗ (D₂ : R →ₗ[ℂ] R) - (D₂ : R →ₗ[ℂ] R) ∘ₗ (D₁ : R →ₗ[ℂ] R))
    (fun a b => by
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, Derivation.coeFn_coe,
        Derivation.leibniz, smul_eq_mul, map_add]
      ring)

lemma comm_apply (D₁ D₂ : Derivation ℂ R R) (f : R) : comm D₁ D₂ f = D₁ (D₂ f) - D₂ (D₁ f) := rfl

lemma E0_X (i : Fin 4) : E 0 (X i) = ![X 3, -X 2, X 1, -X 0] i := by
  fin_cases i <;> simp [E, Vp, Vm, add_apply]
lemma E1_X (i : Fin 4) : E 1 (X i) = ![C I * X 3, -(C I * X 2), -(C I * X 1), C I * X 0] i := by
  fin_cases i <;> simp [E, Vp, Vm, smul_apply, sub_apply, smul_eq_C_mul]
lemma E2_X (i : Fin 4) : E 2 (X i) = ![C I * X 0, C I * X 1, -(C I * X 2), -(C I * X 3)] i := by
  fin_cases i <;> simp [E, V3]

lemma hII : (C I : R) * C I = -1 := by rw [← map_mul, I_mul_I, map_neg, map_one]

lemma two_smul' (x : R) : (2 : ℂ) • x = x + x := two_smul ℂ x

/-- `[E₁, E₂] = c E₃` (as derivations on `R`). -/
theorem bracket_12 (f : R) : E 0 (E 1 f) - E 1 (E 0 f) = c • E 2 f := by
  have : comm (E 0) (E 1) = c • E 2 := by
    apply MvPolynomial.derivation_ext; intro i
    rw [comm_apply, smul_apply]
    fin_cases i <;>
      simp [E0_X, E1_X, E2_X, c, Derivation.leibniz, MvPolynomial.derivation_C, two_smul'] <;> ring
  rw [← comm_apply, this, smul_apply]

/-- `[E₂, E₃] = c E₁`. -/
theorem bracket_23 (f : R) : E 1 (E 2 f) - E 2 (E 1 f) = c • E 0 f := by
  have : comm (E 1) (E 2) = c • E 0 := by
    apply MvPolynomial.derivation_ext; intro i
    rw [comm_apply, smul_apply]
    fin_cases i <;>
      simp [E0_X, E1_X, E2_X, c, Derivation.leibniz, MvPolynomial.derivation_C, two_smul'] <;>
      first | linear_combination (2 * X 0) * hII | linear_combination (-2 * X 0) * hII | linear_combination (2 * X 1) * hII | linear_combination (-2 * X 1) * hII | linear_combination (2 * X 2) * hII | linear_combination (-2 * X 2) * hII | linear_combination (2 * X 3) * hII | linear_combination (-2 * X 3) * hII
  rw [← comm_apply, this, smul_apply]

/-- `[E₃, E₁] = c E₂`. -/
theorem bracket_31 (f : R) : E 2 (E 0 f) - E 0 (E 2 f) = c • E 1 f := by
  have : comm (E 2) (E 0) = c • E 1 := by
    apply MvPolynomial.derivation_ext; intro i
    rw [comm_apply, smul_apply]
    fin_cases i <;>
      simp [E0_X, E1_X, E2_X, c, Derivation.leibniz, MvPolynomial.derivation_C, two_smul'] <;> ring
  rw [← comm_apply, this, smul_apply]

/-- `|z|² = z₁ z̄₁ + z₂ z̄₂`. -/
noncomputable def normSq : R := X 0 * X 2 + X 1 * X 3

/-- The frame fields are tangent to the spheres `|z| = r` (in particular to `S³`). -/
theorem frame_tangent (a : Fin 3) : E a normSq = 0 := by
  fin_cases a <;> simp [normSq, Derivation.leibniz, E0_X, E1_X, E2_X] <;> ring

/-! ## Frame vector calculus -/

/-- A (complex) vector field `Σ f_a E_a`, recorded by its frame components. -/
abbrev VF := Fin 3 → R

/-- `curl F = Σ_k (ε_{ijk} E_i f_j − c f_k) E_k` (Cartan formula, orthonormal frame). -/
noncomputable def curlFrame (F : VF) : VF :=
  ![E 1 (F 2) - E 2 (F 1) - c • F 0, E 2 (F 0) - E 0 (F 2) - c • F 1,
    E 0 (F 1) - E 1 (F 0) - c • F 2]

/-- `div F = Σ_a E_a f_a` (the frame fields are Killing, hence divergence-free). -/
noncomputable def divFrame (F : VF) : R := ∑ a, E a (F a)

/-- Complex-bilinear dot product in the orthonormal frame. -/
noncomputable def dotFrame (F G : VF) : R := ∑ a, F a * G a

/-- `X = E₁ + i E₂` (`= 2 V₋`). -/
noncomputable def Xplus : VF := ![1, C I, 0]

/-- A holomorphic polynomial `p(z₁, z₂)` as a function on `ℂ²`. -/
noncomputable def lift (p : MvPolynomial (Fin 2) ℂ) : R := rename (![0, 1] : Fin 2 → Fin 4) p

lemma Vm_lift (p : MvPolynomial (Fin 2) ℂ) : Vm (lift p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [lift, MvPolynomial.derivation_C]
  | add p q hp hq => rw [lift, map_add, map_add]; rw [lift] at hp hq; rw [hp, hq, add_zero]
  | mul_X p j h =>
    rw [lift] at h ⊢
    rw [map_mul, Derivation.leibniz, h, rename_X]
    fin_cases j <;> simp [Vm]

lemma V3_lift (p : MvPolynomial (Fin 2) ℂ) :
    V3 (lift p) = C I * lift (∑ i, X i * pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [lift, MvPolynomial.derivation_C]
  | add p q hp hq =>
    simp only [lift] at hp hq ⊢
    simp only [map_add, mul_add, Finset.sum_add_distrib, hp, hq]
  | mul_X p j h =>
    rw [lift] at h ⊢
    rw [map_mul, Derivation.leibniz, h, rename_X]
    fin_cases j <;> simp [V3, lift, Fin.sum_univ_two, Derivation.leibniz, pderiv_X, Pi.single_apply] <;>
      ring

lemma E2_lift_hom (p : MvPolynomial (Fin 2) ℂ) {m : ℕ} (hp : p.IsHomogeneous m) :
    E 2 (lift p) = C I * (C (m : ℂ) * lift p) := by
  have h := APEX.S3.Sphere.sum_X_mul_pderiv' hp
  change V3 (lift p) = _
  rw [V3_lift, h, lift, map_nsmul, nsmul_eq_mul, lift]
  simp

lemma E_C_mul (a : Fin 3) (z : ℂ) (f : R) : E a (C z * f) = C z * E a f := by
  rw [Derivation.leibniz, MvPolynomial.derivation_C, smul_zero, add_zero, smul_eq_mul]

/-- **FBS3R-W087#0.**  For `p ∈ ℂ[z₁,z₂]` homogeneous of degree `m`, the field `F₀ = p X`
satisfies `curl F₀ = (m+2) F₀`, `div F₀ = 0` and `F₀·F₀ = 0` (frame model above). -/
theorem holomorphic_beltrami (p : MvPolynomial (Fin 2) ℂ) {m : ℕ} (hp : p.IsHomogeneous m) :
    curlFrame (lift p • Xplus) = ((m : ℂ) + 2) • (lift p • Xplus) ∧
    divFrame (lift p • Xplus) = 0 ∧
    dotFrame (lift p • Xplus) (lift p • Xplus) = 0 := by
  have h0 : E 0 (lift p) = Vp (lift p) := by simp [E, add_apply, Vm_lift]
  have h1 : E 1 (lift p) = C I * Vp (lift p) := by
    simp [E, smul_apply, sub_apply, Vm_lift, smul_eq_C_mul]
  have h2 := E2_lift_hom p hp
  have hI : ∀ a : Fin 3, E a (lift p * C I) = C I * E a (lift p) := fun a => by
    rw [mul_comm, E_C_mul]
  refine ⟨?_, ?_, ?_⟩
  · funext k
    fin_cases k <;>
      simp [curlFrame, Xplus, hI, h0, h1, h2, c, smul_eq_C_mul]
    · linear_combination (-((m : R) * lift p)) * hII
    · ring
  · simp [divFrame, Xplus, Fin.sum_univ_three, hI, h0, h1]
    linear_combination Vp (lift p) * hII
  · simp [dotFrame, Xplus, Fin.sum_univ_three]
    linear_combination (lift p * lift p) * hII

/-! ## Maxwell equations (Riemann–Silberstein form) -/

lemma curlFrame_smul (a : ℂ) (F : VF) : curlFrame (a • F) = a • curlFrame F := by
  funext k; fin_cases k <;> simp [curlFrame, map_smul, smul_sub, smul_comm a c]

lemma divFrame_smul (a : ℂ) (F : VF) : divFrame (a • F) = a • divFrame F := by
  simp [divFrame, map_smul, Finset.smul_sum]

lemma dotFrame_smul (a : ℂ) (F G : VF) : dotFrame (a • F) (a • G) = (a * a) • dotFrame F G := by
  simp only [dotFrame, Pi.smul_apply, Finset.smul_sum, smul_mul_smul_comm]

/-- Frequency `ω = m + 2`. -/
noncomputable def omega (m : ℕ) : ℂ := (m : ℂ) + 2
/-- Time factor `e^{−iωt}`. -/
noncomputable def phase (m : ℕ) (t : ℝ) : ℂ := Complex.exp (-(I * omega m) * t)
/-- Riemann–Silberstein field `𝓕(t) = e^{−iωt} p X`. -/
noncomputable def RS (p : MvPolynomial (Fin 2) ℂ) (m : ℕ) (t : ℝ) : VF :=
  phase m t • (lift p • Xplus)

/-- **Exact Maxwell solution.**  For `p` homogeneous of degree `m`, `𝓕(t) = e^{−i(m+2)t} p X`
solves `i ∂ₜ 𝓕 = curl 𝓕`, `div 𝓕 = 0` (source-free Maxwell equations for `𝓕 = 𝓔 + i𝓑`), and is
null, `𝓕·𝓕 = 0`, for every `t`; `∂ₜ` acts on the scalar time factor, whose derivative is given. -/
theorem holomorphic_maxwell (p : MvPolynomial (Fin 2) ℂ) {m : ℕ} (hp : p.IsHomogeneous m)
    (t : ℝ) :
    HasDerivAt (phase m) (-(I * omega m) * phase m t) t ∧
    I • ((-(I * omega m) * phase m t) • (lift p • Xplus)) = curlFrame (RS p m t) ∧
    divFrame (RS p m t) = 0 ∧ dotFrame (RS p m t) (RS p m t) = 0 := by
  obtain ⟨hc, hd, hn⟩ := holomorphic_beltrami p hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
      simpa using (hasDerivAt_id t).ofReal_comp
    have h2 := (h1.const_mul (-(I * omega m))).cexp
    have h3 : HasDerivAt (phase m)
        (Complex.exp (-(I * omega m) * t) * (-(I * omega m) * 1)) t := h2
    convert h3 using 1
    rw [phase]; ring
  · rw [RS, curlFrame_smul, hc, smul_smul, smul_smul]
    congr 1
    simp only [omega]
    ring_nf
    rw [I_sq]; ring
  · rw [RS, divFrame_smul, hd, smul_zero]
  · rw [RS, dotFrame_smul, hn, smul_zero]

end APEX.Archive.W087

namespace APEX.S3

open APEX.Archive.W087 in
/-- The claim's `lean_target`, under its catalogue name (`p • Xplus` read as `lift p • Xplus`). -/
theorem holomorphic_beltrami (p : MvPolynomial (Fin 2) ℂ) {m : ℕ} (hp : p.IsHomogeneous m) :
    curlFrame (lift p • Xplus) = ((m : ℂ) + 2) • (lift p • Xplus) ∧
    divFrame (lift p • Xplus) = 0 ∧ dotFrame (lift p • Xplus) (lift p • Xplus) = 0 :=
  APEX.Archive.W087.holomorphic_beltrami p hp

end APEX.S3

