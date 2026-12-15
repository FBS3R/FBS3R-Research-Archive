import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Projection
import Mathlib.Basic.Complex.Basic
import APEX.S3.Sphere

/-!
# The Dirac spectrum of the round `S³` (left-invariant frame on `SU(2)`)

`S³ = SU(2)` (unit quaternions).  The left-invariant vector fields `x ↦ x·i, x·j, x·k` are
`E₁ = L₀₁ + L₃₂`, `E₂ = L₀₂ + L₁₃`, `E₃ = L₀₃ + L₂₁` with `L_{ab} = x_a∂_b − x_b∂_a`.

Proved identities of operators on polynomials (any field of characteristic `0`):
* `frame_casimir`: `E₁² + E₂² + E₃² = qΔ − E² − 2E` (the spherical Laplacian of `Sphere.lean`);
* `bracket_12/23/31`: `[E₁,E₂] = 2E₃`, `[E₂,E₃] = 2E₁`, `[E₃,E₁] = 2E₂`;
* `E1_mem`, `E2_mem`, `E3_mem`: each `E_a` maps `H_k` to itself.

Spinors on `S³` are trivialised by this frame: a spinor field is a pair `(u, v)` of functions,
and the Dirac operator is `D = i(σ₁E₁ + σ₂E₂ + σ₃E₃) + 3/2` (Bär 1996; the identification of the
spin-geometric Dirac operator with this formula through the frame is not formalised — Mathlib
has no spin geometry).  On `W_k = H_k ⊗ ℂ²` (`dim = 2(k+1)²`) we prove:
* `D0_sq`: `D₀² = 2i D₀ − k(k+2)` for `D₀ = Σ σ_a E_a`;
* `trace_D0`: `tr D₀ = 0`;
* **`dirac_spectrum`**: `W_k = ker(D₀ − i(k+2)) ⊕ ker(D₀ + ik)` with dimensions `k(k+1)` and
  `(k+1)(k+2)`; i.e. `D = iD₀ + 3/2` has eigenvalue `k + 3/2` with multiplicity `(k+1)(k+2)` and
  `−(k + 1/2)` with multiplicity `k(k+1)`.  Together over `k`: eigenvalues `±(n + 3/2)`,
  multiplicity `(n+1)(n+2)` each (`n ≥ 0`).
-/

open MvPolynomial

namespace APEX.S3.Dirac

open APEX.S3.Sphere

section Frame

variable {K : Type*} [Field K] [CharZero K]

/-- `L_{ab} f = x_a ∂_b f − x_b ∂_a f`. -/
noncomputable def Lg (a b : Fin 4) (f : Poly4 K) : Poly4 K := X a * pderiv b f - X b * pderiv a f

noncomputable def E1 (f : Poly4 K) : Poly4 K := Lg 0 1 f + Lg 3 2 f
noncomputable def E2 (f : Poly4 K) : Poly4 K := Lg 0 2 f + Lg 1 3 f
noncomputable def E3 (f : Poly4 K) : Poly4 K := Lg 0 3 f + Lg 2 1 f

/-- normal form of second derivatives -/
lemma pd_comm (a b : Fin 4) (f : Poly4 K) : pderiv a (pderiv b f) = pderiv b (pderiv a f) :=
  pderiv_comm a b f

theorem frame_casimir (f : Poly4 K) :
    E1 (E1 f) + E2 (E2 f) + E3 (E3 f) = sphLap f := by
  simp only [E1, E2, E3, Lg, sphLap, lap, euler, qq, Fin.sum_univ_four, map_add, map_sub,
    Derivation.leibniz, pderiv_X, smul_eq_mul, Pi.single_apply]
  simp only [pd_comm 1 0 f, pd_comm 2 0 f, pd_comm 3 0 f, pd_comm 2 1 f, pd_comm 3 1 f,
    pd_comm 3 2 f]
  simp
  ring

theorem bracket_12 (f : Poly4 K) : E1 (E2 f) - E2 (E1 f) = 2 * E3 f := by
  simp only [E1, E2, E3, Lg, map_add, map_sub, Derivation.leibniz, pderiv_X, smul_eq_mul,
    Pi.single_apply]
  simp only [pd_comm 1 0 f, pd_comm 2 0 f, pd_comm 3 0 f, pd_comm 2 1 f, pd_comm 3 1 f,
    pd_comm 3 2 f]
  simp
  ring

theorem bracket_23 (f : Poly4 K) : E2 (E3 f) - E3 (E2 f) = 2 * E1 f := by
  simp only [E1, E2, E3, Lg, map_add, map_sub, Derivation.leibniz, pderiv_X, smul_eq_mul,
    Pi.single_apply]
  simp only [pd_comm 1 0 f, pd_comm 2 0 f, pd_comm 3 0 f, pd_comm 2 1 f, pd_comm 3 1 f,
    pd_comm 3 2 f]
  simp
  ring

theorem bracket_31 (f : Poly4 K) : E3 (E1 f) - E1 (E3 f) = 2 * E2 f := by
  simp only [E1, E2, E3, Lg, map_add, map_sub, Derivation.leibniz, pderiv_X, smul_eq_mul,
    Pi.single_apply]
  simp only [pd_comm 1 0 f, pd_comm 2 0 f, pd_comm 3 0 f, pd_comm 2 1 f, pd_comm 3 1 f,
    pd_comm 3 2 f]
  simp
  ring

lemma lap_X_mul (a : Fin 4) (g : Poly4 K) : lap (X a * g) = X a * lap g + 2 * pderiv a g := by
  rw [lap_mul]
  have h1 : lap (X a : Poly4 K) = 0 := by
    simp only [lap, pderiv_X]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases h : a = i
    · subst h; simp
    · simp [Pi.single_apply, h]
  have h2 : ∑ i, pderiv i (X a : Poly4 K) * pderiv i g = pderiv a g := by
    simp [pderiv_X, Pi.single_apply]
  rw [h1, h2]; ring

lemma lap_pderiv (b : Fin 4) (f : Poly4 K) : lap (pderiv b f) = pderiv b (lap f) := by
  simp only [lap, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pderiv_comm b i, pderiv_comm b i]

/-- `Δ` commutes with `L_{ab}`. -/
lemma lap_Lg (a b : Fin 4) (f : Poly4 K) : lap (Lg a b f) = Lg a b (lap f) := by
  rw [Lg, lap_sub, lap_X_mul, lap_X_mul, lap_pderiv, lap_pderiv, Lg, pderiv_comm a b]
  ring

end Frame

/-! ## Linear-map form and invariance of `H_k` -/

section Linear

variable {K : Type*} [Field K] [CharZero K]

lemma Lg_add (a b : Fin 4) (f g : Poly4 K) : Lg a b (f + g) = Lg a b f + Lg a b g := by
  simp only [Lg, map_add]; ring

lemma Lg_smul (a b : Fin 4) (c : K) (f : Poly4 K) : Lg a b (c • f) = c • Lg a b f := by
  simp only [Lg, smul_eq_C_mul, pderiv_C_mul]; ring

variable (K) in
/-- `L_{ab}` as a linear map. -/
noncomputable def LgL (a b : Fin 4) : Poly4 K →ₗ[K] Poly4 K where
  toFun := Lg a b
  map_add' := Lg_add a b
  map_smul' := Lg_smul a b

lemma Lg_mem_PP {a b : Fin 4} {f : Poly4 K} {k : ℕ} (hf : f ∈ PP K k) : Lg a b f ∈ PP K k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h0 : ∀ i, pderiv i f = 0 := by
      intro i
      by_cases hz : f = 0
      · simp [hz]
      · have hdeg : f.totalDegree = 0 := (show f.IsHomogeneous 0 from hf).totalDegree hz
        rw [totalDegree_eq_zero_iff_eq_C.mp hdeg, pderiv_C]
    simp [Lg, h0]
  · have hX : ∀ a b : Fin 4, X a * pderiv b f ∈ PP K k := by
      intro a b
      have h1 := isHomogeneous_pderiv' (i := b) (show f.IsHomogeneous k from hf)
      have h2 := (isHomogeneous_X K a).mul h1
      rwa [show 1 + (k - 1) = k by omega] at h2
    exact Submodule.sub_mem _ (hX a b) (hX b a)

lemma Lg_mem_HH {a b : Fin 4} {f : Poly4 K} {k : ℕ} (hf : f ∈ HH K k) : Lg a b f ∈ HH K k := by
  refine ⟨Lg_mem_PP hf.1, ?_⟩
  show lapL K (Lg a b f) = 0
  change lap (Lg a b f) = 0
  have : lap f = 0 := hf.2
  rw [lap_Lg, this]; simp [Lg]

variable (K) in
noncomputable def E1L : Poly4 K →ₗ[K] Poly4 K := LgL K 0 1 + LgL K 3 2
variable (K) in
noncomputable def E2L : Poly4 K →ₗ[K] Poly4 K := LgL K 0 2 + LgL K 1 3
variable (K) in
noncomputable def E3L : Poly4 K →ₗ[K] Poly4 K := LgL K 0 3 + LgL K 2 1

lemma E1L_apply (f : Poly4 K) : E1L K f = E1 f := rfl
lemma E2L_apply (f : Poly4 K) : E2L K f = E2 f := rfl
lemma E3L_apply (f : Poly4 K) : E3L K f = E3 f := rfl

lemma E1_mem {f : Poly4 K} {k : ℕ} (hf : f ∈ HH K k) : E1 f ∈ HH K k :=
  Submodule.add_mem _ (Lg_mem_HH hf) (Lg_mem_HH hf)
lemma E2_mem {f : Poly4 K} {k : ℕ} (hf : f ∈ HH K k) : E2 f ∈ HH K k :=
  Submodule.add_mem _ (Lg_mem_HH hf) (Lg_mem_HH hf)
lemma E3_mem {f : Poly4 K} {k : ℕ} (hf : f ∈ HH K k) : E3 f ∈ HH K k :=
  Submodule.add_mem _ (Lg_mem_HH hf) (Lg_mem_HH hf)

/-- On `H_k`: `E₁² + E₂² + E₃² = −k(k+2)`. -/
lemma casimir_HH {f : Poly4 K} {k : ℕ} (hf : f ∈ HH K k) :
    E1 (E1 f) + E2 (E2 f) + E3 (E3 f) = -((k * (k + 2) : ℕ) : Poly4 K) * f := by
  rw [frame_casimir, sphLap_of_harmonic hf]

end Linear

/-! ## A two-eigenvalue lemma -/

section TwoRoots

open Module LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- If `(T − a)(T − b) = 0` with `a ≠ b`, then `V = ker(T−a) ⊕ ker(T−b)` dimensionwise and
`tr T = a·dim ker(T−a) + b·dim ker(T−b)`. -/
theorem two_roots (T : V →ₗ[ℂ] V) (a b : ℂ) (hab : a ≠ b)
    (hT : ∀ v, T (T v) = (a + b) • T v - (a * b) • v) :
    finrank ℂ (ker (T - a • LinearMap.id)) + finrank ℂ (ker (T - b • LinearMap.id)) = finrank ℂ V ∧
    trace ℂ V T = a * finrank ℂ (ker (T - a • LinearMap.id))
      + b * finrank ℂ (ker (T - b • LinearMap.id)) := by
  have hd : a - b ≠ 0 := sub_ne_zero.mpr hab
  set P : V →ₗ[ℂ] V := (a - b)⁻¹ • (T - b • LinearMap.id) with hP
  have hPv : ∀ v, P v = (a - b)⁻¹ • (T v - b • v) := fun v => rfl
  have key : ∀ v, T (P v) = a • P v := by
    intro v
    rw [hPv, map_smul, map_sub, map_smul, hT]
    module
  have hidem : IsIdempotentElem P := by
    show P * P = P
    ext v
    show P (P v) = P v
    rw [hPv (P v), key, ← sub_smul, smul_smul, inv_mul_cancel₀ hd, one_smul]
  have hrange : range P = ker (T - a • LinearMap.id) := by
    ext v
    simp only [mem_range, mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
    constructor
    · rintro ⟨w, rfl⟩
      rw [key, sub_self]
    · intro hv
      refine ⟨v, ?_⟩
      rw [hPv, sub_eq_zero.mp hv, ← sub_smul, smul_smul, inv_mul_cancel₀ hd, one_smul]
  have hker : ker P = ker (T - b • LinearMap.id) := by
    ext v
    simp only [mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
    rw [hPv]
    constructor
    · intro h; exact (smul_eq_zero.mp h).resolve_left (inv_ne_zero hd)
    · intro h; rw [h, smul_zero]
  have hrn := LinearMap.finrank_range_add_finrank_ker P
  have htrP : trace ℂ V P = finrank ℂ (range P) := hidem.isProj_range.trace
  refine ⟨by rw [← hrange, ← hker]; exact hrn, ?_⟩
  have hTP : T = b • LinearMap.id + (a - b) • P := by
    ext v
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, hPv, smul_smul,
      mul_inv_cancel₀ hd, one_smul]
    abel
  rw [← hrange, ← hker]
  conv_lhs => rw [hTP]
  rw [map_add, map_smul, map_smul, trace_id, htrP]
  have hrn' : (finrank ℂ V : ℂ) = (finrank ℂ (range P) : ℂ) + (finrank ℂ (ker P) : ℂ) := by
    exact_mod_cast hrn.symm
  rw [hrn', smul_eq_mul, smul_eq_mul]
  ring

end TwoRoots

/-! ## The Dirac operator on `W_k = H_k ⊗ ℂ²` -/

section Spinor

open Module LinearMap Complex

variable (k : ℕ)

instance instFDHH : FiniteDimensional ℂ (HH ℂ k) :=
  Module.finite_of_finrank_pos (by rw [finrank_HH]; positivity)

noncomputable def e1 : HH ℂ k →ₗ[ℂ] HH ℂ k := (E1L ℂ).restrict fun _ hf => E1_mem hf
noncomputable def e2 : HH ℂ k →ₗ[ℂ] HH ℂ k := (E2L ℂ).restrict fun _ hf => E2_mem hf
noncomputable def e3 : HH ℂ k →ₗ[ℂ] HH ℂ k := (E3L ℂ).restrict fun _ hf => E3_mem hf

/-- `D₀ = σ₁E₁ + σ₂E₂ + σ₃E₃` on spinors `(u, v)`:
`D₀(u,v) = (E₃u + E₁v − iE₂v, E₁u + iE₂u − E₃v)`. -/
noncomputable def D0 : (HH ℂ k × HH ℂ k) →ₗ[ℂ] (HH ℂ k × HH ℂ k) :=
  LinearMap.prod ((e3 k).coprod (e1 k - I • e2 k)) ((e1 k + I • e2 k).coprod (-e3 k))

lemma D0_fst (w : HH ℂ k × HH ℂ k) :
    ((D0 k w).1 : Poly4 ℂ) = E3 (w.1 : Poly4 ℂ) + E1 (w.2 : Poly4 ℂ) - I • E2 (w.2 : Poly4 ℂ) := by
  simp [D0, e1, e2, e3, E1L_apply, E2L_apply, E3L_apply]; abel

lemma D0_snd (w : HH ℂ k × HH ℂ k) :
    ((D0 k w).2 : Poly4 ℂ) = E1 (w.1 : Poly4 ℂ) + I • E2 (w.1 : Poly4 ℂ) - E3 (w.2 : Poly4 ℂ) := by
  simp [D0, e1, e2, e3, E1L_apply, E2L_apply, E3L_apply]; abel

lemma E1_add (f g : Poly4 ℂ) : E1 (f + g) = E1 f + E1 g := map_add (E1L ℂ) f g
lemma E2_add (f g : Poly4 ℂ) : E2 (f + g) = E2 f + E2 g := map_add (E2L ℂ) f g
lemma E3_add (f g : Poly4 ℂ) : E3 (f + g) = E3 f + E3 g := map_add (E3L ℂ) f g
lemma E1_sub (f g : Poly4 ℂ) : E1 (f - g) = E1 f - E1 g := map_sub (E1L ℂ) f g
lemma E2_sub (f g : Poly4 ℂ) : E2 (f - g) = E2 f - E2 g := map_sub (E2L ℂ) f g
lemma E3_sub (f g : Poly4 ℂ) : E3 (f - g) = E3 f - E3 g := map_sub (E3L ℂ) f g
lemma E1_smul (c : ℂ) (f : Poly4 ℂ) : E1 (c • f) = c • E1 f := map_smul (E1L ℂ) c f
lemma E2_smul (c : ℂ) (f : Poly4 ℂ) : E2 (c • f) = c • E2 f := map_smul (E2L ℂ) c f
lemma E3_smul (c : ℂ) (f : Poly4 ℂ) : E3 (c • f) = c • E3 f := map_smul (E3L ℂ) c f

lemma two_mul_eq_smul (f : Poly4 ℂ) : (2 : Poly4 ℂ) * f = (2 : ℂ) • f := by
  rw [smul_eq_C_mul, map_ofNat]

lemma casimir_smul {f : Poly4 ℂ} (hf : f ∈ HH ℂ k) :
    E1 (E1 f) + E2 (E2 f) + E3 (E3 f) = -((k * (k + 2) : ℕ) : ℂ) • f := by
  rw [casimir_HH hf, smul_eq_C_mul, map_neg, map_natCast]

/-- **`D₀² = 2i D₀ − k(k+2)`** on `W_k`. -/
theorem D0_sq (w : HH ℂ k × HH ℂ k) :
    D0 k (D0 k w) = (2 * I) • D0 k w - ((k * (k + 2) : ℕ) : ℂ) • w := by
  obtain ⟨u, v⟩ := w
  have hu := casimir_smul k u.2
  have hv := casimir_smul k v.2
  have b12 := fun f => (bracket_12 (K := ℂ) f).trans (two_mul_eq_smul _)
  have b23 := fun f => (bracket_23 (K := ℂ) f).trans (two_mul_eq_smul _)
  have b31 := fun f => (bracket_31 (K := ℂ) f).trans (two_mul_eq_smul _)
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · simp only [D0_fst, D0_snd, Prod.fst_sub, Prod.smul_fst, Submodule.coe_sub, Submodule.coe_smul]
    simp only [E1_add, E2_add, E3_add, E1_sub, E2_sub, E3_sub, E1_smul, E2_smul, E3_smul]
    simp only [smul_sub, smul_add, smul_smul, Complex.I_mul_I]
    linear_combination (norm := (match_scalars <;> ring_nf <;> (try simp only [I_sq]) <;> ring_nf)) hu + I • b12 (u : Poly4 ℂ) + b31 (v : Poly4 ℂ)
      + I • b23 (v : Poly4 ℂ)
  · simp only [D0_fst, D0_snd, Prod.snd_sub, Prod.smul_snd, Submodule.coe_sub, Submodule.coe_smul]
    simp only [E1_add, E2_add, E3_add, E1_sub, E2_sub, E3_sub, E1_smul, E2_smul, E3_smul]
    simp only [smul_sub, smul_add, smul_smul, Complex.I_mul_I]
    linear_combination (norm := (match_scalars <;> ring_nf <;> (try simp only [I_sq]) <;> ring_nf)) hv - b31 (u : Poly4 ℂ) + I • b23 (u : Poly4 ℂ)
      - I • b12 (v : Poly4 ℂ)

/-- Trace of a block operator. -/
lemma trace_block {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    (A B C D : M →ₗ[ℂ] M) :
    trace ℂ (M × M) (LinearMap.prod (A.coprod B) (C.coprod D)) = trace ℂ M A + trace ℂ M D := by
  have e : LinearMap.prod (A.coprod B) (C.coprod D)
      = inl ℂ M M ∘ₗ (A ∘ₗ fst ℂ M M) + inl ℂ M M ∘ₗ (B ∘ₗ snd ℂ M M)
        + inr ℂ M M ∘ₗ (C ∘ₗ fst ℂ M M) + inr ℂ M M ∘ₗ (D ∘ₗ snd ℂ M M) := by
    ext x <;> simp
  rw [e, map_add, map_add, map_add, trace_comp_comm' (A ∘ₗ fst ℂ M M) (inl ℂ M M),
    trace_comp_comm' (B ∘ₗ snd ℂ M M) (inl ℂ M M), trace_comp_comm' (C ∘ₗ fst ℂ M M) (inr ℂ M M),
    trace_comp_comm' (D ∘ₗ snd ℂ M M) (inr ℂ M M)]
  have h1 : (A ∘ₗ fst ℂ M M) ∘ₗ inl ℂ M M = A := by ext; simp
  have h2 : (B ∘ₗ snd ℂ M M) ∘ₗ inl ℂ M M = 0 := by ext; simp
  have h3 : (C ∘ₗ fst ℂ M M) ∘ₗ inr ℂ M M = 0 := by ext; simp
  have h4 : (D ∘ₗ snd ℂ M M) ∘ₗ inr ℂ M M = D := by ext; simp
  rw [h1, h2, h3, h4, LinearMap.map_zero]; ring

theorem trace_D0 : trace ℂ _ (D0 k) = 0 := by
  rw [D0, trace_block, LinearMap.map_neg (trace ℂ (HH ℂ k)) (e3 k), add_neg_cancel]

/-- **Dirac spectrum on `W_k`.** `D₀` has exactly the eigenvalues `i(k+2)` and `−ik`, with
eigenspaces of dimensions `k(k+1)` and `(k+1)(k+2)` which together span `W_k`
(`dim W_k = 2(k+1)²`).  For `D = iD₀ + 3/2`: eigenvalue `−(k + 1/2)` with multiplicity
`k(k+1)` and `k + 3/2` with multiplicity `(k+1)(k+2)`. -/
theorem dirac_spectrum :
    finrank ℂ (ker (D0 k - (I * (k + 2)) • LinearMap.id)) = k * (k + 1) ∧
    finrank ℂ (ker (D0 k - (-I * k) • LinearMap.id)) = (k + 1) * (k + 2) ∧
    finrank ℂ (ker (D0 k - (I * (k + 2)) • LinearMap.id))
      + finrank ℂ (ker (D0 k - (-I * k) • LinearMap.id)) = 2 * (k + 1) ^ 2 := by
  have hab : I * (k + 2) ≠ -I * k := by
    intro h
    have : I * (2 * k + 2) = 0 := by linear_combination h
    rcases mul_eq_zero.mp this with h' | h'
    · exact I_ne_zero h'
    · have : (2 * (k : ℂ) + 2) ≠ 0 := by exact_mod_cast (show 2 * k + 2 ≠ 0 by omega)
      exact this h'
  have hT : ∀ w, D0 k (D0 k w) = (I * (k + 2) + -I * k) • D0 k w
      - (I * (k + 2) * (-I * k)) • w := by
    intro w
    rw [D0_sq]
    congr 2
    · ring
    · push_cast; ring_nf; rw [I_sq]; ring
  obtain ⟨hsum, htr⟩ := two_roots (D0 k) _ _ hab hT
  have hW : finrank ℂ (HH ℂ k × HH ℂ k) = 2 * (k + 1) ^ 2 := by
    rw [Module.finrank_prod, finrank_HH]; ring
  rw [hW] at hsum
  rw [trace_D0] at htr
  set mA := finrank ℂ (ker (D0 k - (I * (k + 2)) • LinearMap.id))
  set mB := finrank ℂ (ker (D0 k - (-I * k) • LinearMap.id))
  have hrel : ((k + 2) * mA : ℂ) = (k * mB : ℂ) := by
    have : I * (((k : ℂ) + 2) * mA - k * mB) = 0 := by linear_combination -htr
    have := (mul_eq_zero.mp this).resolve_left I_ne_zero
    linear_combination this
  have hrelN : (k + 2) * mA = k * mB := by exact_mod_cast hrel
  have hA : mA = k * (k + 1) := by
    have h2 : 2 * (k + 1) * mA = 2 * (k + 1) * (k * (k + 1)) := by
      have : mB = 2 * (k + 1) ^ 2 - mA := by omega
      have hle : mA ≤ 2 * (k + 1) ^ 2 := by omega
      rw [this, Nat.mul_sub] at hrelN
      have : k * mA ≤ k * (2 * (k + 1) ^ 2) := Nat.mul_le_mul_left k hle
      zify [this] at hrelN
      zify
      nlinarith [hrelN]
    exact Nat.eq_of_mul_eq_mul_left (by positivity) h2
  refine ⟨hA, ?_, by rw [hsum]⟩
  have : (k + 1) * (k + 2) + k * (k + 1) = 2 * (k + 1) ^ 2 := by ring
  omega

/-- **Dirac degeneracy.**  For every `n ≥ 0`, the eigenvalue `n + 3/2` of `D = iD₀ + 3/2` (from
level `n`) and the eigenvalue `−(n + 3/2)` (from level `n + 1`) each have multiplicity
`(n+1)(n+2)`, so `|D| = n + 3/2` has total multiplicity `2(n+1)(n+2)`. -/
theorem dirac_degeneracy (n : ℕ) :
    finrank ℂ (ker (D0 n - (-I * n) • LinearMap.id)) = (n + 1) * (n + 2) ∧
    finrank ℂ (ker (D0 (n + 1) - (I * ((n + 1 : ℕ) + 2)) • LinearMap.id)) = (n + 1) * (n + 2) ∧
    finrank ℂ (ker (D0 n - (-I * n) • LinearMap.id))
      + finrank ℂ (ker (D0 (n + 1) - (I * ((n + 1 : ℕ) + 2)) • LinearMap.id))
      = 2 * (n + 1) * (n + 2) := by
  have h1 := (dirac_spectrum n).2.1
  have h2 := (dirac_spectrum (n + 1)).1
  rw [h2.trans (by ring : (n + 1) * (n + 1 + 1) = (n + 1) * (n + 2))] at *
  refine ⟨h1, rfl, ?_⟩
  rw [h1]; ring

end Spinor

end APEX.S3.Dirac
