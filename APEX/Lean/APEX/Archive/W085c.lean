import APEX.Archive.W087

/-!
# FBS3R-W085#0 — projected quadratic convection vanishes on every signed curl shell;
# Grassmannian of exact reductions (Lemma "polarized single-shell cancellation" and
# Thm "Grassmannian family of exact reductions")

Paper: *Geometric Reduction, Killing-Response Reconstruction, and Spectral Tomography for
Navier–Stokes Flow on the Round Three-Sphere* (2026-09-22), Lemma 2.1 and Theorem 3.1.

## Model (explicit coordinates; inputs are stated)
We use the left-invariant (Killing) frame model of `APEX.Archive.W087`: functions are
`R = ℂ[z₁,z₂,z̄₁,z̄₂]`, the frame `E₁,E₂,E₃` are explicit derivations of `R` (the `SU(2)` generators
on `S³`), with structure equations `[E_i,E_j] = c ε_{ijk} E_k`, `c = −2` (proved in W087).
A vector field is `u = Σ u_a E_a` (`VF = Fin 3 → R`).  We define in this frame
* `dirD u f = Σ u_i E_i f` (the vector field `u` acting on functions),
* `cross u v` (`(u×v)_k = ε_{ijk} u_i v_j`), `grad f = (E_a f)_a`, `dotFrame` (W087),
* `nabla u v = (dirD u v_k)_k + (c/2) u × v` — **the Levi-Civita connection** of the round metric
  in which the frame is orthonormal.  Justification proved here (not assumed): `nabla` is
  torsion-free (`nabla_torsion_free`: `∇_u v − ∇_v u = [u,v]` as derivations, using the W087
  structure equations) and metric (`nabla_metric`); by Koszul uniqueness these two properties
  characterise the Levi-Civita connection.  `curl` of W087 equals `Σ ε_{ijk} (∇_{E_i} v)_j`
  (`curl_eq_nabla`).
* The Leray projector is modelled by its defining property: any linear `P : VF → VF` that
  annihilates all gradients (`P (grad f) = 0`).  `B(u,v) = P ∇_u v`, `Q(u,v) = ½(B(u,v)+B(v,u))`.
* Signed curl shell (`R = 1`): `shell μ = {u | curl u = μ u}` with `μ = σ(k+2)`; Stokes operator
  `A = curl² − 4` on divergence-free fields (so that `A = κ_k = k(k+4)` on `E_{k,σ}`, paper (2.4)).
  The identification of `shell (σ(k+2))` with the paper's `E_{k,σ}` (spectral decomposition,
  dimension `(k+1)(k+3)`) is the model boundary and is not formalised.

## Proved (no sorry, standard axioms)
* `convection_identity`: `∇_u v + ∇_v u = grad⟨u,v⟩ − u × curl v − v × curl u` for all `u, v`.
* `shell_cancel`: `u, v ∈ shell μ ⇒ ∇_u v + ∇_v u = grad⟨u,v⟩`.
* `Q_shell_zero` (**Lemma, exact**): for every Leray-type `P`, every `μ` and `u, v ∈ shell μ`,
  `Q(u,v) = 0`; in particular `Q(u,u) = 0`.
* `A_shell`: `A u = (μ² − 4) u` on `shell μ`.
* `grassmannian_exact_reduction` (**Theorem 3.1, unforced part**): for every real subspace
  `L ⊆ shell μ` (`μ` real): `A L ⊆ L`, `Q(L,L) = 0`, and for `u₀ ∈ L`,
  `u(t) = e^{−νκt} u₀` (`κ = μ² − 4`) solves `∂ₜu + ν A u + Q(u,u) = 0`, `u(t) ∈ L`.
* `holomorphic_shell_cancel`: non-vacuity — for holomorphic `p, q` homogeneous of the same
  degree `m`, `pX, qX ∈ shell (m+2)` and `Q(pX, qX) = 0`.
-/

namespace APEX.Archive.W085c

open APEX.Archive.W087 MvPolynomial

/-- Frame cross product `(u×v)_k = ε_{ijk} u_i v_j`. -/
noncomputable def cross (u v : VF) : VF :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- Gradient `grad f = Σ_a (E_a f) E_a`. -/
noncomputable def grad (f : R) : VF := fun a => E a f

/-- The vector field `u = Σ u_i E_i` acting on a function. -/
noncomputable def dirD (u : VF) (f : R) : R := ∑ i, u i * E i f

/-- Levi-Civita connection in the Killing frame: `∇_u v = Σ_k (u·v_k) E_k + (c/2) u × v`. -/
noncomputable def nabla (u v : VF) : VF := fun k => dirD u (v k) + C (c / 2) * cross u v k

lemma smul_C (z : ℂ) (f : R) : z • f = C z * f := smul_eq_C_mul f z

lemma E_C (a : Fin 3) (z : ℂ) : E a (C z) = 0 := MvPolynomial.derivation_C _ _

/-- Structure equations in the form `E_i E_j f − E_j E_i f = c E_k f`. -/
lemma br12 (f : R) : E 0 (E 1 f) - E 1 (E 0 f) = C c * E 2 f := by rw [bracket_12, smul_C]
lemma br23 (f : R) : E 1 (E 2 f) - E 2 (E 1 f) = C c * E 0 f := by rw [bracket_23, smul_C]
lemma br31 (f : R) : E 2 (E 0 f) - E 0 (E 2 f) = C c * E 1 f := by rw [bracket_31, smul_C]

/-- **Torsion-freeness**: `[u, v] = ∇_u v − ∇_v u` as derivations on `R`. -/
theorem nabla_torsion_free (u v : VF) (f : R) :
    dirD u (dirD v f) - dirD v (dirD u f) = dirD (fun k => nabla u v k - nabla v u k) f := by
  simp only [dirD, nabla, Fin.sum_univ_three, cross, map_add, Derivation.leibniz, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  have hc : C (c / 2) * 2 = (C c : R) := by
    rw [show (2 : R) = C 2 from rfl, ← map_mul]; congr 1; ring
  linear_combination (u 0 * v 1 - u 1 * v 0) * br12 f + (u 1 * v 2 - u 2 * v 1) * br23 f
    + (u 2 * v 0 - u 0 * v 2) * br31 f
    - ((u 0 * v 1 - u 1 * v 0) * E 2 f + (u 1 * v 2 - u 2 * v 1) * E 0 f
      + (u 2 * v 0 - u 0 * v 2) * E 1 f) * hc

/-- Basis frame field `E_a` as a vector field. -/
noncomputable def basis (a : Fin 3) : VF := fun i => if i = a then 1 else 0

/-- **Metric compatibility**: `E_a⟨u,v⟩ = ⟨∇_{E_a} u, v⟩ + ⟨u, ∇_{E_a} v⟩`. -/
theorem nabla_metric (a : Fin 3) (u v : VF) :
    E a (dotFrame u v) = dotFrame (nabla (basis a) u) v + dotFrame u (nabla (basis a) v) := by
  fin_cases a <;>
    simp [dotFrame, nabla, dirD, basis, cross, Fin.sum_univ_three, Derivation.leibniz] <;> ring

/-- The curl of W087 is `Σ ε_{ijk} (∇_{E_i} v)_j`. -/
theorem curl_eq_nabla (v : VF) :
    curlFrame v = ![nabla (basis 1) v 2 - nabla (basis 2) v 1,
      nabla (basis 2) v 0 - nabla (basis 0) v 2, nabla (basis 0) v 1 - nabla (basis 1) v 0] := by
  have hc : C (c / 2) * 2 = (C c : R) := by
    rw [show (2 : R) = C 2 from rfl, ← map_mul]; congr 1; ring
  funext k
  fin_cases k <;> simp [curlFrame, nabla, dirD, basis, cross, smul_C]
  · linear_combination (v 0) * hc
  · linear_combination (v 1) * hc
  · linear_combination (v 2) * hc

/-- **Convection identity** on an oriented Riemannian 3-manifold, in the frame model:
`∇_u v + ∇_v u = grad⟨u,v⟩ − u × curl v − v × curl u`. -/
theorem convection_identity (u v : VF) :
    (fun k => nabla u v k + nabla v u k) =
      fun k => grad (dotFrame u v) k - cross u (curlFrame v) k - cross v (curlFrame u) k := by
  funext k
  fin_cases k <;>
    simp [nabla, dirD, grad, dotFrame, cross, curlFrame, Fin.sum_univ_three,
      Derivation.leibniz, smul_C] <;> ring

/-- Signed curl shell with curl-eigenvalue `μ` (radius `R = 1`; `μ = σ(k+2)`). -/
def shell (μ : ℂ) : Set VF := {u | curlFrame u = μ • u}

/-- On one signed shell, `∇_u v + ∇_v u` is the gradient of `⟨u,v⟩`. -/
theorem shell_cancel {μ : ℂ} {u v : VF} (hu : u ∈ shell μ) (hv : v ∈ shell μ) :
    (fun k => nabla u v k + nabla v u k) = grad (dotFrame u v) := by
  rw [convection_identity]
  simp only [shell, Set.mem_ofPred_eq] at hu hv
  rw [hu, hv]
  funext k
  fin_cases k <;> simp [cross, smul_C] <;> ring

/-- `B(u,v) = P ∇_u v` for a Leray-type projector `P`. -/
noncomputable def Bop (P : VF →ₗ[ℂ] VF) (u v : VF) : VF := P (nabla u v)
/-- `Q(u,v) = ½ (B(u,v) + B(v,u))`. -/
noncomputable def Qop (P : VF →ₗ[ℂ] VF) (u v : VF) : VF := (1 / 2 : ℂ) • (Bop P u v + Bop P v u)

/-- **Polarized single-shell cancellation (exact).**  For every linear `P` annihilating
gradients (the Leray projector), every curl eigenvalue `μ` and all `u, v` in the same signed
shell, `Q(u,v) = 0`. -/
theorem Q_shell_zero (P : VF →ₗ[ℂ] VF) (hP : ∀ f, P (grad f) = 0) {μ : ℂ} {u v : VF}
    (hu : u ∈ shell μ) (hv : v ∈ shell μ) : Qop P u v = 0 := by
  have h := shell_cancel hu hv
  have : Bop P u v + Bop P v u = P (grad (dotFrame u v)) := by
    rw [Bop, Bop, ← map_add, ← h]; rfl
  rw [Qop, this, hP, smul_zero]

/-- Projected quadratic convection `Q(u,u)` vanishes on every signed shell. -/
theorem Q_shell_zero_diag (P : VF →ₗ[ℂ] VF) (hP : ∀ f, P (grad f) = 0) {μ : ℂ} {u : VF}
    (hu : u ∈ shell μ) : Qop P u u = 0 := Q_shell_zero P hP hu hu

/-- Stokes operator on divergence-free fields, `A = curl² − 4` (`R = 1`). -/
noncomputable def Aop (u : VF) : VF := curlFrame (curlFrame u) - (4 : ℂ) • u

theorem A_shell {μ : ℂ} {u : VF} (hu : u ∈ shell μ) : Aop u = (μ ^ 2 - 4) • u := by
  simp only [shell, Set.mem_ofPred_eq] at hu
  rw [Aop, hu, curlFrame_smul, hu, smul_smul, ← sub_smul, sq]

lemma shell_smul {μ : ℂ} {u : VF} (hu : u ∈ shell μ) (a : ℂ) : a • u ∈ shell μ := by
  simp only [shell, Set.mem_ofPred_eq] at hu ⊢
  rw [curlFrame_smul, hu, smul_comm]

/-- **Theorem 3.1 (Grassmannian family of exact reductions), unforced.**  Let `μ` be real and
`L` any real linear subspace of `shell μ`.  Then `A L ⊆ L`, `Q(L,L) = 0`, and for `u₀ ∈ L` the
curve `u(t) = e^{−νκt} u₀` (`κ = μ² − 4`) stays in `L` and solves `∂ₜu + νAu + Q(u,u) = 0`
(`∂ₜ` acting on the scalar factor, whose derivative is given). -/
theorem grassmannian_exact_reduction (P : VF →ₗ[ℂ] VF) (hP : ∀ f, P (grad f) = 0) (μ : ℝ)
    (L : Submodule ℝ VF) (hL : (L : Set VF) ⊆ shell (μ : ℂ)) :
    (∀ u ∈ L, Aop u ∈ L) ∧ (∀ u ∈ L, ∀ v ∈ L, Qop P u v = 0) ∧
    ∀ (ν : ℝ) (u₀ : VF), u₀ ∈ L → ∀ t : ℝ,
      (Real.exp (-(ν * (μ ^ 2 - 4)) * t) • u₀ ∈ L) ∧
      HasDerivAt (fun s => Real.exp (-(ν * (μ ^ 2 - 4)) * s))
        (-(ν * (μ ^ 2 - 4)) * Real.exp (-(ν * (μ ^ 2 - 4)) * t)) t ∧
      (-(ν * (μ ^ 2 - 4)) * Real.exp (-(ν * (μ ^ 2 - 4)) * t)) • u₀
        + ν • Aop (Real.exp (-(ν * (μ ^ 2 - 4)) * t) • u₀)
        + Qop P (Real.exp (-(ν * (μ ^ 2 - 4)) * t) • u₀) (Real.exp (-(ν * (μ ^ 2 - 4)) * t) • u₀)
        = 0 := by
  have hA : ∀ u ∈ L, Aop u = (μ ^ 2 - 4 : ℝ) • u := by
    intro u hu
    rw [A_shell (hL hu)]
    rw [← Complex.coe_smul]; push_cast; rfl
  refine ⟨fun u hu => by rw [hA u hu]; exact L.smul_mem _ hu,
    fun u hu v hv => Q_shell_zero P hP (hL hu) (hL hv), ?_⟩
  intro ν u₀ hu₀ t
  have hut : Real.exp (-(ν * (μ ^ 2 - 4)) * t) • u₀ ∈ L := L.smul_mem _ hu₀
  refine ⟨hut, ?_, ?_⟩
  · have h := ((hasDerivAt_id' t).const_mul (-(ν * (μ ^ 2 - 4)))).exp
    convert h using 1
    ring
  · rw [Q_shell_zero P hP (hL hut) (hL hut), add_zero, hA _ hut, smul_smul, smul_smul, ← add_smul]
    convert zero_smul ℝ u₀ using 2
    ring

open APEX.Archive.W087 in
/-- Non-vacuity: holomorphic Hopf–Beltrami fields of the same degree lie in one signed shell and
do not interact through `Q`. -/
theorem holomorphic_shell_cancel (P : VF →ₗ[ℂ] VF) (hP : ∀ f, P (grad f) = 0)
    (p q : MvPolynomial (Fin 2) ℂ) {m : ℕ} (hp : p.IsHomogeneous m) (hq : q.IsHomogeneous m) :
    lift p • Xplus ∈ shell ((m : ℂ) + 2) ∧ lift q • Xplus ∈ shell ((m : ℂ) + 2) ∧
      Qop P (lift p • Xplus) (lift q • Xplus) = 0 := by
  have h1 : lift p • Xplus ∈ shell ((m : ℂ) + 2) := (holomorphic_beltrami p hp).1
  have h2 : lift q • Xplus ∈ shell ((m : ℂ) + 2) := (holomorphic_beltrami q hq).1
  exact ⟨h1, h2, Q_shell_zero P hP h1 h2⟩

end APEX.Archive.W085c

