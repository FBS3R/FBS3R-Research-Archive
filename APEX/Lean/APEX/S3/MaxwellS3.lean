import APEX.S3.DiracS3

/-!
# The Maxwell spectrum of the round `S³` (left-invariant frame on `SU(2)`)

A vector field (equivalently a 1-form) on `S³ = SU(2)` is written in the orthonormal left-invariant
frame `E₁, E₂, E₃` of `DiracS3.lean` as `A = Σ aᵢ Eᵢ`.  At level `k` the components lie in
`H_k ⊗ ℂ³` (`dim = 3(k+1)²`).  We use the frame operators

* `grad f = (E₁f, E₂f, E₃f)`, `div a = E₁a₁ + E₂a₂ + E₃a₃`,
* `X a = (E₂a₃ − E₃a₂, E₃a₁ − E₁a₃, E₁a₂ − E₂a₁)`  (i.e. `(Xa)ᵢ = εᵢⱼₖ Eⱼ aₖ`),
* `curl = X − 2`  (the frame expression of `∗d`; the `−2` is the curl of the frame itself,
  `[Eᵢ,Eⱼ] = 2εᵢⱼₖEₖ`).  The identification with the Riemannian `∗d` is not formalised —
  Mathlib has no differential forms on manifolds — so `curl` is taken as this definition.  The
  sanity identities `curl ∘ grad = 0` and `div ∘ curl = 0` are proved (`curl_grad`, `div_curl`).

Proved (all levels, exact dimensions):
* `X_sq`: `X² = grad ∘ div + 2X + k(k+2)` on `H_k ⊗ ℂ³`;
* `three_roots`: a three-eigenvalue trace lemma (Lagrange projectors);
* **`maxwell_spectrum`** (`k ≥ 1`): `curl` is diagonalisable on `H_k ⊗ ℂ³` with eigenvalues
  `0` (multiplicity `(k+1)²`, exactly the gradients), `k` (multiplicity `(k−1)(k+1)`) and
  `−(k+2)` (multiplicity `(k+1)(k+3)`); the nonzero eigenspaces are divergence-free;
* `maxwell_level_zero`: on `H_0 ⊗ ℂ³` (left-invariant fields) `curl = −2`, dimension `3`;
* **`maxwell_degeneracy`**: for every `n ≥ 2` the transverse modes with `|curl| = n`
  (photon frequency `ω = n`) have total dimension `2(n² − 1)`.
-/

open MvPolynomial Module LinearMap

namespace APEX.S3.Maxwell

open APEX.S3.Sphere APEX.S3.Dirac

/-! ## A three-eigenvalue trace lemma -/

section ThreeRoots

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Lagrange projector onto the `x`-eigenspace. -/
noncomputable def lagr (T : V →ₗ[ℂ] V) (x y z : ℂ) : V →ₗ[ℂ] V :=
  ((x - y) * (x - z))⁻¹ • (T ∘ₗ T - (y + z) • T + (y * z) • LinearMap.id)

lemma lagr_apply (T : V →ₗ[ℂ] V) (x y z : ℂ) (v : V) :
    lagr T x y z v = ((x - y) * (x - z))⁻¹ • (T (T v) - (y + z) • T v + (y * z) • v) := rfl

lemma lagr_facts (T : V →ₗ[ℂ] V) (x y z : ℂ) (hxy : x ≠ y) (hxz : x ≠ z)
    (hT : ∀ v, T (T (T v)) = (x + y + z) • T (T v) - (x * y + y * z + z * x) • T v
      + (x * y * z) • v) :
    trace ℂ V (lagr T x y z) = finrank ℂ (ker (T - x • LinearMap.id)) := by
  have hd : (x - y) * (x - z) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hxy) (sub_ne_zero.mpr hxz)
  set c := ((x - y) * (x - z))⁻¹ with hc
  have key : ∀ v, T (lagr T x y z v) = x • lagr T x y z v := by
    intro v
    rw [lagr_apply, map_smul, map_add, map_sub, map_smul, map_smul, hT]
    module
  have hidem : IsIdempotentElem (lagr T x y z) := by
    show lagr T x y z * lagr T x y z = lagr T x y z
    ext v
    show lagr T x y z (lagr T x y z v) = lagr T x y z v
    set w := lagr T x y z v
    have h2 : T (T w) = (x * x) • w := by rw [key, map_smul, key, smul_smul]
    rw [lagr_apply, h2, key]
    have : c • ((x * x) • w - (y + z) • x • w + (y * z) • w) = (c * ((x - y) * (x - z))) • w := by
      module
    rw [this, hc, inv_mul_cancel₀ hd, one_smul]
  have hrange : range (lagr T x y z) = ker (T - x • LinearMap.id) := by
    ext v
    simp only [mem_range, mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
    constructor
    · rintro ⟨w, rfl⟩
      rw [key, sub_self]
    · intro hv
      have hv' : T v = x • v := sub_eq_zero.mp hv
      refine ⟨v, ?_⟩
      rw [lagr_apply, hv', map_smul, hv']
      have : c • (x • x • v - (y + z) • x • v + (y * z) • v) = (c * ((x - y) * (x - z))) • v := by
        module
      rw [this, hc, inv_mul_cancel₀ hd, one_smul]
  rw [hidem.isProj_range.trace, hrange]

/-- If `(T − a)(T − b)(T − c) = 0` with distinct `a, b, c`, the eigenspace dimensions add up to
`dim V`, and `tr T`, `tr T²` are the corresponding weighted sums. -/
theorem three_roots (T : V →ₗ[ℂ] V) (a b c : ℂ) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hT : ∀ v, T (T (T v)) = (a + b + c) • T (T v) - (a * b + b * c + c * a) • T v
      + (a * b * c) • v) :
    finrank ℂ (ker (T - a • LinearMap.id)) + finrank ℂ (ker (T - b • LinearMap.id))
      + finrank ℂ (ker (T - c • LinearMap.id)) = finrank ℂ V ∧
    trace ℂ V T = a * finrank ℂ (ker (T - a • LinearMap.id))
      + b * finrank ℂ (ker (T - b • LinearMap.id)) + c * finrank ℂ (ker (T - c • LinearMap.id)) ∧
    trace ℂ V (T ∘ₗ T) = a ^ 2 * finrank ℂ (ker (T - a • LinearMap.id))
      + b ^ 2 * finrank ℂ (ker (T - b • LinearMap.id))
      + c ^ 2 * finrank ℂ (ker (T - c • LinearMap.id)) := by
  have ha := lagr_facts T a b c hab hac hT
  have hb := lagr_facts T b a c hab.symm hbc (fun v => by rw [hT v]; module)
  have hc := lagr_facts T c a b hac.symm hbc.symm (fun v => by rw [hT v]; module)
  have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hac' : a - c ≠ 0 := sub_ne_zero.mpr hac
  have hbc' : b - c ≠ 0 := sub_ne_zero.mpr hbc
  have hba' : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hca' : c - a ≠ 0 := sub_ne_zero.mpr hac.symm
  have hcb' : c - b ≠ 0 := sub_ne_zero.mpr hbc.symm
  have hid : (LinearMap.id : V →ₗ[ℂ] V) = lagr T a b c + lagr T b a c + lagr T c a b := by
    ext v
    simp only [LinearMap.id_apply, LinearMap.add_apply, lagr_apply]
    match_scalars <;> field_simp <;> ring
  have hT1 : T = a • lagr T a b c + b • lagr T b a c + c • lagr T c a b := by
    ext v
    simp only [LinearMap.add_apply, LinearMap.smul_apply, lagr_apply]
    match_scalars <;> field_simp <;> ring
  have hT2 : T ∘ₗ T = a ^ 2 • lagr T a b c + b ^ 2 • lagr T b a c + c ^ 2 • lagr T c a b := by
    ext v
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, lagr_apply]
    match_scalars <;> field_simp <;> ring
  refine ⟨?_, ?_, ?_⟩
  · have h := congrArg (trace ℂ V) hid
    rw [trace_id, map_add, map_add, ha, hb, hc] at h
    exact_mod_cast h.symm
  · conv_lhs => rw [hT1]
    rw [map_add, map_add, map_smul, map_smul, map_smul, ha, hb, hc, smul_eq_mul, smul_eq_mul,
      smul_eq_mul]
  · conv_lhs => rw [hT2]
    rw [ map_add, map_add, map_smul, map_smul, map_smul, ha, hb, hc, smul_eq_mul, smul_eq_mul,
      smul_eq_mul]

end ThreeRoots

/-! ## Trace on a product -/

lemma trace_prod_eq {M N : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    [AddCommGroup N] [Module ℂ N] [FiniteDimensional ℂ N] (f : (M × N) →ₗ[ℂ] (M × N)) :
    trace ℂ (M × N) f = trace ℂ M (fst ℂ M N ∘ₗ f ∘ₗ inl ℂ M N)
      + trace ℂ N (snd ℂ M N ∘ₗ f ∘ₗ inr ℂ M N) := by
  have hid : f = inl ℂ M N ∘ₗ (fst ℂ M N ∘ₗ f) + inr ℂ M N ∘ₗ (snd ℂ M N ∘ₗ f) := by
    ext x <;> simp
  conv_lhs => rw [hid]
  rw [map_add, trace_comp_comm' (fst ℂ M N ∘ₗ f) (inl ℂ M N),
    trace_comp_comm' (snd ℂ M N ∘ₗ f) (inr ℂ M N), LinearMap.comp_assoc, LinearMap.comp_assoc]

/-! ## Frame operators on `H_k ⊗ ℂ³` -/

section Frame

variable (k : ℕ)

local notation "M" => HH ℂ k
local notation "W" => HH ℂ k × HH ℂ k × HH ℂ k

/-- projections onto the three components -/
noncomputable def p1 : W →ₗ[ℂ] M := fst ℂ M (M × M)
noncomputable def p2 : W →ₗ[ℂ] M := fst ℂ M M ∘ₗ snd ℂ M (M × M)
noncomputable def p3 : W →ₗ[ℂ] M := snd ℂ M M ∘ₗ snd ℂ M (M × M)

/-- `grad f = (E₁f, E₂f, E₃f)` -/
noncomputable def grad : M →ₗ[ℂ] W := (e1 k).prod ((e2 k).prod (e3 k))

/-- `div a = E₁a₁ + E₂a₂ + E₃a₃` -/
noncomputable def dv : W →ₗ[ℂ] M := e1 k ∘ₗ p1 k + e2 k ∘ₗ p2 k + e3 k ∘ₗ p3 k

/-- `(Xa)ᵢ = εᵢⱼₖ Eⱼ aₖ` -/
noncomputable def X : W →ₗ[ℂ] W :=
  (e2 k ∘ₗ p3 k - e3 k ∘ₗ p2 k).prod
    ((e3 k ∘ₗ p1 k - e1 k ∘ₗ p3 k).prod (e1 k ∘ₗ p2 k - e2 k ∘ₗ p1 k))

/-- the frame curl `∗d = X − 2` -/
noncomputable def curl : W →ₗ[ℂ] W := X k - (2 : ℂ) • LinearMap.id

variable {k}

lemma coe_e1 (f : M) : ((e1 k f : M) : Poly4 ℂ) = E1 (f : Poly4 ℂ) := rfl
lemma coe_e2 (f : M) : ((e2 k f : M) : Poly4 ℂ) = E2 (f : Poly4 ℂ) := rfl
lemma coe_e3 (f : M) : ((e3 k f : M) : Poly4 ℂ) = E3 (f : Poly4 ℂ) := rfl

lemma X_1 (w : W) : ((X k w).1 : Poly4 ℂ) = E2 (w.2.2 : Poly4 ℂ) - E3 (w.2.1 : Poly4 ℂ) := rfl
lemma X_2 (w : W) : ((X k w).2.1 : Poly4 ℂ) = E3 (w.1 : Poly4 ℂ) - E1 (w.2.2 : Poly4 ℂ) := rfl
lemma X_3 (w : W) : ((X k w).2.2 : Poly4 ℂ) = E1 (w.2.1 : Poly4 ℂ) - E2 (w.1 : Poly4 ℂ) := rfl
lemma dv_apply (w : W) : ((dv k w : M) : Poly4 ℂ) =
    E1 (w.1 : Poly4 ℂ) + E2 (w.2.1 : Poly4 ℂ) + E3 (w.2.2 : Poly4 ℂ) := rfl
lemma grad_1 (f : M) : ((grad k f).1 : Poly4 ℂ) = E1 (f : Poly4 ℂ) := rfl
lemma grad_2 (f : M) : ((grad k f).2.1 : Poly4 ℂ) = E2 (f : Poly4 ℂ) := rfl
lemma grad_3 (f : M) : ((grad k f).2.2 : Poly4 ℂ) = E3 (f : Poly4 ℂ) := rfl

lemma E1_zero : E1 (0 : Poly4 ℂ) = 0 := map_zero (E1L ℂ)
lemma E2_zero : E2 (0 : Poly4 ℂ) = 0 := map_zero (E2L ℂ)
lemma E3_zero : E3 (0 : Poly4 ℂ) = 0 := map_zero (E3L ℂ)

lemma W_ext {v w : W} (h1 : (v.1 : Poly4 ℂ) = w.1) (h2 : (v.2.1 : Poly4 ℂ) = w.2.1)
    (h3 : (v.2.2 : Poly4 ℂ) = w.2.2) : v = w :=
  Prod.ext (Subtype.ext h1) (Prod.ext (Subtype.ext h2) (Subtype.ext h3))

lemma b12 (f : Poly4 ℂ) : E1 (E2 f) - E2 (E1 f) = (2 : ℂ) • E3 f :=
  (bracket_12 f).trans (two_mul_eq_smul _)
lemma b23 (f : Poly4 ℂ) : E2 (E3 f) - E3 (E2 f) = (2 : ℂ) • E1 f :=
  (bracket_23 f).trans (two_mul_eq_smul _)
lemma b31 (f : Poly4 ℂ) : E3 (E1 f) - E1 (E3 f) = (2 : ℂ) • E2 f :=
  (bracket_31 f).trans (two_mul_eq_smul _)

/-- `X ∘ grad = 2 grad` -/
theorem X_grad (f : M) : X k (grad k f) = (2 : ℂ) • grad k f := by
  apply W_ext
  · rw [X_1, Prod.smul_fst, Submodule.coe_smul, grad_1, grad_2, grad_3, b23]
  · rw [X_2, Prod.smul_snd, Prod.smul_fst, Submodule.coe_smul, grad_1, grad_2, grad_3, b31]
  · rw [X_3, Prod.smul_snd, Prod.smul_snd, Submodule.coe_smul, grad_1, grad_2, grad_3, b12]

/-- `div ∘ X = 2 div` -/
theorem dv_X (w : W) : dv k (X k w) = (2 : ℂ) • dv k w := by
  apply Subtype.ext
  rw [dv_apply, Submodule.coe_smul, dv_apply, X_1, X_2, X_3]
  simp only [E1_sub, E2_sub, E3_sub]
  linear_combination (norm := module) b23 (w.1 : Poly4 ℂ) + b31 (w.2.1 : Poly4 ℂ)
    + b12 (w.2.2 : Poly4 ℂ)

/-- `curl ∘ grad = 0` -/
theorem curl_grad (f : M) : curl k (grad k f) = 0 := by
  simp [curl, X_grad]

/-- `div ∘ curl = 0` -/
theorem div_curl (w : W) : dv k (curl k w) = 0 := by
  simp [curl, dv_X]

/-- **`X² = grad ∘ div + 2X + k(k+2)`** on `H_k ⊗ ℂ³`. -/
theorem X_sq (w : W) :
    X k (X k w) = grad k (dv k w) + (2 : ℂ) • X k w + ((k * (k + 2) : ℕ) : ℂ) • w := by
  have h1 := casimir_smul k w.1.2
  have h2 := casimir_smul k w.2.1.2
  have h3 := casimir_smul k w.2.2.2
  apply W_ext
  · simp only [X_1, X_2, X_3, Prod.fst_add, Prod.smul_fst, Submodule.coe_add, Submodule.coe_smul,
      grad_1, dv_apply, E1_add, E2_sub, E3_sub, E1_smul]
    linear_combination (norm := module) -h1 - b12 (w.2.1 : Poly4 ℂ) + b31 (w.2.2 : Poly4 ℂ)
  · simp only [X_1, X_2, X_3, Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst,
      Submodule.coe_add, Submodule.coe_smul, grad_2, dv_apply, E2_add, E1_sub, E3_sub, E2_smul]
    linear_combination (norm := module) -h2 - b23 (w.2.2 : Poly4 ℂ) + b12 (w.1 : Poly4 ℂ)
  · simp only [X_1, X_2, X_3, Prod.snd_add, Prod.smul_snd, Submodule.coe_add, Submodule.coe_smul,
      grad_3, dv_apply, E3_add, E1_sub, E2_sub, E3_smul]
    linear_combination (norm := module) -h3 - b31 (w.1 : Poly4 ℂ) + b23 (w.2.1 : Poly4 ℂ)

/-- the cubic `(X − 2)(X − (k+2))(X + k) = 0` -/
theorem X_cubic (w : W) :
    X k (X k (X k w)) = (4 : ℂ) • X k (X k w) - (4 - ((k * (k + 2) : ℕ) : ℂ)) • X k w
      + (-2 * ((k * (k + 2) : ℕ) : ℂ)) • w := by
  have hgd : grad k (dv k w) = X k (X k w) - (2 : ℂ) • X k w - ((k * (k + 2) : ℕ) : ℂ) • w := by
    rw [X_sq]; abel
  rw [X_sq (X k w), dv_X, map_smul, hgd]
  module

end Frame

/-! ## Traces -/

section Traces

variable (k : ℕ)

local notation "M" => HH ℂ k
local notation "W" => HH ℂ k × HH ℂ k × HH ℂ k

lemma finrank_W : finrank ℂ W = 3 * (k + 1) ^ 2 := by
  rw [Module.finrank_prod, Module.finrank_prod, finrank_HH]; ring

theorem trace_X : trace ℂ W (X k) = 0 := by
  rw [trace_prod_eq, trace_prod_eq]
  have h1 : fst ℂ M (M × M) ∘ₗ X k ∘ₗ inl ℂ M (M × M) = 0 := by
    ext f : 1; apply Subtype.ext
    show ((X k (f, 0, 0)).1 : Poly4 ℂ) = 0
    rw [X_1]; simp [E2_zero, E3_zero]
  have h2 : fst ℂ M M ∘ₗ (snd ℂ M (M × M) ∘ₗ X k ∘ₗ inr ℂ M (M × M)) ∘ₗ inl ℂ M M = 0 := by
    ext f : 1; apply Subtype.ext
    show ((X k (0, f, 0)).2.1 : Poly4 ℂ) = 0
    rw [X_2]; simp [E1_zero, E3_zero]
  have h3 : snd ℂ M M ∘ₗ (snd ℂ M (M × M) ∘ₗ X k ∘ₗ inr ℂ M (M × M)) ∘ₗ inr ℂ M M = 0 := by
    ext f : 1; apply Subtype.ext
    show ((X k (0, 0, f)).2.2 : Poly4 ℂ) = 0
    rw [X_3]; simp [E1_zero, E2_zero]
  rw [h1, h2, h3]; simp

lemma dv_grad (f : M) : dv k (grad k f) = (-((k * (k + 2) : ℕ) : ℂ)) • f := by
  apply Subtype.ext
  rw [dv_apply, grad_1, grad_2, grad_3, Submodule.coe_smul, casimir_smul k f.2, neg_smul]

theorem trace_X_sq :
    trace ℂ W (X k ∘ₗ X k) = 2 * ((k * (k + 2) : ℕ) : ℂ) * (k + 1) ^ 2 := by
  have e : X k ∘ₗ X k = grad k ∘ₗ dv k + (2 : ℂ) • X k
      + ((k * (k + 2) : ℕ) : ℂ) • LinearMap.id := by
    refine LinearMap.ext fun w => ?_
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply]
    exact X_sq w
  have hdg : dv k ∘ₗ grad k = (-((k * (k + 2) : ℕ) : ℂ)) • LinearMap.id := by
    refine LinearMap.ext fun f => ?_
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply]
    exact dv_grad k f
  rw [e, map_add, map_add, trace_comp_comm', hdg, map_smul, map_smul, map_smul, trace_X, trace_id,
    trace_id, finrank_W, finrank_HH]
  simp only [smul_eq_mul]; push_cast; ring

end Traces

/-! ## The spectrum -/

section Spectrum

variable {k : ℕ}

local notation "M" => HH ℂ k
local notation "W" => HH ℂ k × HH ℂ k × HH ℂ k

lemma grad_injective (hk : 1 ≤ k) : Function.Injective (grad k) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  have h := dv_grad k f
  rw [hf, map_zero] at h
  have hc : (-((k * (k + 2) : ℕ) : ℂ)) ≠ 0 := by
    rw [neg_ne_zero, Nat.cast_ne_zero]; positivity
  exact ((smul_eq_zero.mp h.symm).resolve_left hc)

lemma ker_curl_shift (μ ν : ℂ) (h : ν = μ + 2) :
    ker (curl k - μ • LinearMap.id) = ker (X k - ν • LinearMap.id) := by
  congr 1
  refine LinearMap.ext fun w => ?_
  simp only [curl, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, h]
  module

/-- eigenvectors of `curl` with nonzero eigenvalue are divergence-free (transverse) -/
theorem transverse {μ : ℂ} (hμ : μ ≠ 0) {w : W} (hw : w ∈ ker (curl k - μ • LinearMap.id)) :
    dv k w = 0 := by
  have hw' : curl k w = μ • w := by
    simpa [sub_eq_zero] using hw
  have := div_curl (k := k) w
  rw [hw', map_smul] at this
  exact (smul_eq_zero.mp this).resolve_left hμ

/-- **Maxwell spectrum on `H_k ⊗ ℂ³`, `k ≥ 1`.**  `curl = X − 2` has eigenvalues `0`, `k`,
`−(k+2)` with multiplicities `(k+1)²`, `(k−1)(k+1)`, `(k+1)(k+3)`, exhausting `3(k+1)²`; the
`0`-eigenspace is exactly the space of gradients. -/
theorem maxwell_spectrum (hk : 1 ≤ k) :
    finrank ℂ (ker (curl k)) = (k + 1) ^ 2 ∧
    ker (curl k) = range (grad k) ∧
    finrank ℂ (ker (curl k - (k : ℂ) • LinearMap.id)) = (k - 1) * (k + 1) ∧
    finrank ℂ (ker (curl k - (-((k : ℂ) + 2)) • LinearMap.id)) = (k + 1) * (k + 3) ∧
    finrank ℂ (ker (curl k)) + finrank ℂ (ker (curl k - (k : ℂ) • LinearMap.id))
      + finrank ℂ (ker (curl k - (-((k : ℂ) + 2)) • LinearMap.id)) = 3 * (k + 1) ^ 2 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h0 : ker (curl (j + 1)) = ker (X (j + 1) - (2 : ℂ) • LinearMap.id) := rfl
  have hA := ker_curl_shift (k := j + 1) ((j + 1 : ℕ) : ℂ) (((j + 1 : ℕ) : ℂ) + 2) rfl
  have hB := ker_curl_shift (k := j + 1) (-(((j + 1 : ℕ) : ℂ) + 2)) (-((j + 1 : ℕ) : ℂ))
    (by ring)
  have hroots := three_roots (X (j + 1)) 2 ((j + 1 : ℕ) + 2) (-((j + 1 : ℕ) : ℂ))
    (by intro h; have : ((j + 1 : ℕ) : ℂ) = 0 := by linear_combination -h
        exact absurd (by exact_mod_cast this : j + 1 = 0) (by omega))
    (by intro h; push_cast at h; have : ((j + 3 : ℕ) : ℂ) = 0 := by push_cast; linear_combination h
        exact absurd (by exact_mod_cast this : j + 3 = 0) (by omega))
    (by intro h; push_cast at h
        have : ((2 * j + 4 : ℕ) : ℂ) = 0 := by push_cast; linear_combination h
        exact absurd (by exact_mod_cast this : 2 * j + 4 = 0) (by omega))
    (fun w => by rw [X_cubic]; push_cast; module)
  obtain ⟨hsum, htr, htr2⟩ := hroots
  rw [trace_X, ← h0] at htr
  rw [trace_X_sq, ← h0] at htr2
  rw [finrank_W, ← h0] at hsum
  have hA' : ker (X (j + 1) - (((j + 1 : ℕ) : ℂ) + 2) • LinearMap.id)
      = ker (curl (j + 1) - ((j + 1 : ℕ) : ℂ) • LinearMap.id) := hA.symm
  rw [hA'] at hsum htr htr2
  rw [hB.symm] at hsum htr htr2
  set m0 := finrank ℂ (ker (curl (j + 1)))
  set mA := finrank ℂ (ker (curl (j + 1) - ((j + 1 : ℕ) : ℂ) • LinearMap.id))
  set mB := finrank ℂ (ker (curl (j + 1) - (-(((j + 1 : ℕ) : ℂ) + 2)) • LinearMap.id))
  have hsumC : (m0 : ℂ) + mA + mB = 3 * ((j : ℂ) + 2) ^ 2 := by
    have := congrArg (fun n : ℕ => (n : ℂ)) hsum; push_cast at this; linear_combination this
  push_cast at htr htr2
  -- Lagrange combinations
  have e0 : ((j + 1 : ℂ) * (j + 3)) * m0 = ((j + 1 : ℂ) * (j + 3)) * (j + 2) ^ 2 := by
    linear_combination htr2 - 2 * htr + ((j + 1 : ℂ) * (j + 3)) * hsumC
  have eA : (2 * (j + 1 : ℂ) * (j + 2)) * mA = (2 * (j + 1 : ℂ) * (j + 2)) * (j * (j + 2)) := by
    linear_combination -htr2 - ((j : ℂ) - 1) * htr - 2 * (j + 1) * hsumC
  have e0N : ((j + 1) * (j + 3)) * m0 = ((j + 1) * (j + 3)) * (j + 2) ^ 2 := by exact_mod_cast e0
  have eAN : (2 * (j + 1) * (j + 2)) * mA = (2 * (j + 1) * (j + 2)) * (j * (j + 2)) := by
    exact_mod_cast eA
  have hm0 : m0 = (j + 2) ^ 2 := Nat.eq_of_mul_eq_mul_left (by positivity) e0N
  have hmA : mA = j * (j + 2) := Nat.eq_of_mul_eq_mul_left (by positivity) eAN
  have hsumN : m0 + mA + mB = 3 * (j + 1 + 1) ^ 2 := hsum
  have hmB : mB = (j + 2) * (j + 4) := by
    rw [hm0, hmA] at hsumN
    have : (j + 2) ^ 2 + j * (j + 2) + (j + 2) * (j + 4) = 3 * (j + 1 + 1) ^ 2 := by ring
    omega
  have hgrad : ker (curl (j + 1)) = range (grad (j + 1)) := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · rintro _ ⟨f, rfl⟩
      exact curl_grad f
    · rw [LinearMap.finrank_range_of_inj (grad_injective (by omega)), finrank_HH]
      exact hm0.symm ▸ (by ring)
  refine ⟨hm0.trans (by ring), hgrad, ?_, ?_, hsumN⟩
  · rw [hmA, Nat.add_sub_cancel]
  · rw [hmB]

/-- **Level 0** (left-invariant fields): `curl = −2` on `H_0 ⊗ ℂ³`, of dimension `3`. -/
theorem maxwell_level_zero :
    curl 0 = (-2 : ℂ) • LinearMap.id ∧ finrank ℂ (HH ℂ 0 × HH ℂ 0 × HH ℂ 0) = 3 := by
  have hE : ∀ (a b : Fin 4) (f : HH ℂ 0), Lg a b (f : Poly4 ℂ) = 0 := by
    intro a b f
    have h0 : ∀ i, pderiv i (f : Poly4 ℂ) = 0 := by
      intro i
      by_cases hz : (f : Poly4 ℂ) = 0
      · simp [hz]
      · have hdeg : (f : Poly4 ℂ).totalDegree = 0 :=
          (show (f : Poly4 ℂ).IsHomogeneous 0 from f.2.1).totalDegree hz
        rw [totalDegree_eq_zero_iff_eq_C.mp hdeg, pderiv_C]
    simp [Lg, h0]
  have hX : X 0 = 0 := by
    refine LinearMap.ext fun w => ?_
    apply W_ext <;> simp [X_1, X_2, X_3, E1, E2, E3, hE]
  refine ⟨?_, by rw [finrank_W]; norm_num⟩
  refine LinearMap.ext fun w => ?_
  simp [curl, hX]

/-- **Maxwell degeneracy.**  For every `n ≥ 2`, the transverse modes with `|curl| = n` (photon
frequency `ω = n` on the unit `S³`) — eigenvalue `+n` at level `n`, eigenvalue `−n` at level
`n − 2` — span a space of dimension `2(n² − 1)`. -/
theorem maxwell_degeneracy (n : ℕ) (hn : 2 ≤ n) :
    finrank ℂ (ker (curl n - (n : ℂ) • LinearMap.id))
      + finrank ℂ (ker (curl (n - 2) - (-(n : ℂ)) • LinearMap.id)) = 2 * (n ^ 2 - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show m + 2 - 2 = m by omega]
  have hA := (maxwell_spectrum (k := m + 2) (by omega)).2.2.1
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain ⟨hc, hd⟩ := maxwell_level_zero
    have : ker (curl 0 - (-((0 + 2 : ℕ) : ℂ)) • LinearMap.id) = ⊤ := by
      rw [hc]; ext w; simp
    rw [this, finrank_top, hd, hA]
    norm_num
  · have hB := (maxwell_spectrum (k := m) hm).2.2.2.1
    have e : (-((m + 2 : ℕ) : ℂ)) = -((m : ℂ) + 2) := by push_cast; ring
    rw [e, hB, hA]
    have : (m + 2) ^ 2 - 1 = (m + 1) * (m + 3) := by
      rw [show (m + 2) ^ 2 = (m + 1) * (m + 3) + 1 by ring]; omega
    rw [this, show m + 2 - 1 = m + 1 by omega]; ring

end Spectrum

end APEX.S3.Maxwell
