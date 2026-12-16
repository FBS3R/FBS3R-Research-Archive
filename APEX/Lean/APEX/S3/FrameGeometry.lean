import APEX.S3.DiracS3

/-!
# The SU(2) frames are orthonormal Killing frames of the round `S³`

This file proves, as polynomial identities on `ℝ⁴` (any field of characteristic `0`), the
geometric facts that tie the frame operators of `DiracS3`, `MaxwellS3` and `Berger` to the
Riemannian geometry of the unit sphere `S³ = {q = 1}`, `q = Σ xᵢ²`.

A first-order operator `D = Σ_c v_c ∂_c` has components `v_c = D(x_c)`.  For the frame
`E₁, E₂, E₃` (one `SU(2)` family) and the commuting frame `F₁, F₂, F₃` (the other family):

* `E_tangent`, `F_tangent`: `E_a q = 0` — the fields are tangent to every sphere `q = r²`;
* `E_gram`, `F_gram`: `Σ_c E_a(x_c) E_b(x_c) = δ_ab · q` — on `S³` they are orthonormal, hence
  (three orthonormal tangent vectors in a 3-dimensional tangent space) an orthonormal frame;
* `E_killing`, `F_killing`: `∂_d E_a(x_c) + ∂_c E_a(x_d) = 0` — the component matrix is
  antisymmetric, so each field is a Killing field of `ℝ⁴` tangent to `S³`, hence a Killing field
  of the round `S³`; in particular (`E_div`, `E_normal`) its ambient divergence and the normal
  term `Σ x_c x_d ∂_d E_a(x_c)` vanish, so its Riemannian divergence on `S³` is `0`;
* `F_casimir`: `F₁² + F₂² + F₃² = Δ_{S³}` (as for `E`, `frame_casimir`), `F_bracket_12/23/31`;
* `EF_comm`: `[E_a, F_b] = 0`;
* `berger_frame`: `F₂² + F₃² + s F₁² = Δ_{S³} + (s − 1) F₁²`.

For any orthonormal frame `(e_a)` of a Riemannian 3-manifold, `Δ f = Σ_a (e_a e_a f + (div e_a) e_a f)`
(the definition `Δ = div ∘ grad` written in the frame).  With the facts above this gives
`Δ_{S³} = Σ E_a²` for the round metric, and for the Berger metric with orthonormal frame
`(F₂, F₃, t⁻¹F₁)` (fibre direction `F₁`, the Hopf field) `Δ_t = Δ_{S³} + (t⁻² − 1) F₁²`.
The Hopf field `V = i(E_z − E_w)` of `Berger.lean` is `F₁ = L₀₁ + L₂₃` in real coordinates
(`z₁ = x₀ + i x₁`, `z₂ = x₂ + i x₃`); that change of variables is not formalised here.
-/

open MvPolynomial

namespace APEX.S3.Frame

open APEX.S3.Sphere APEX.S3.Dirac

variable {K : Type*} [Field K] [CharZero K]

noncomputable def F1 (f : Poly4 K) : Poly4 K := Lg 0 1 f + Lg 2 3 f
noncomputable def F2 (f : Poly4 K) : Poly4 K := Lg 0 2 f + Lg 3 1 f
noncomputable def F3 (f : Poly4 K) : Poly4 K := Lg 0 3 f + Lg 1 2 f

/-- the frame as a family -/
noncomputable def fE : Fin 3 → Poly4 K → Poly4 K := ![E1, E2, E3]
noncomputable def fF : Fin 3 → Poly4 K → Poly4 K := ![F1, F2, F3]

section Tangent

theorem E_tangent (a : Fin 3) : fE (K := K) a (qq K) = 0 := by
  fin_cases a <;>
  simp [fE, E1, E2, E3, Lg, qq, Fin.sum_univ_four, pderiv_X, Pi.single_apply] <;> ring

theorem F_tangent (a : Fin 3) : fF (K := K) a (qq K) = 0 := by
  fin_cases a <;>
  simp [fF, F1, F2, F3, Lg, qq, Fin.sum_univ_four, pderiv_X, Pi.single_apply] <;> ring

theorem E_gram (a b : Fin 3) :
    ∑ c : Fin 4, fE (K := K) a (X c) * fE b (X c) = if a = b then qq K else 0 := by
  fin_cases a <;> fin_cases b <;>
  simp [fE, E1, E2, E3, Lg, qq, Fin.sum_univ_four, pderiv_X, Pi.single_apply] <;> ring

theorem F_gram (a b : Fin 3) :
    ∑ c : Fin 4, fF (K := K) a (X c) * fF b (X c) = if a = b then qq K else 0 := by
  fin_cases a <;> fin_cases b <;>
  simp [fF, F1, F2, F3, Lg, qq, Fin.sum_univ_four, pderiv_X, Pi.single_apply] <;> ring

theorem E_killing (a : Fin 3) (c d : Fin 4) :
    pderiv d (fE (K := K) a (X c)) + pderiv c (fE a (X d)) = 0 := by
  fin_cases a <;> fin_cases c <;> fin_cases d <;>
  simp [fE, E1, E2, E3, Lg, pderiv_X, Pi.single_apply]

theorem F_killing (a : Fin 3) (c d : Fin 4) :
    pderiv d (fF (K := K) a (X c)) + pderiv c (fF a (X d)) = 0 := by
  fin_cases a <;> fin_cases c <;> fin_cases d <;>
  simp [fF, F1, F2, F3, Lg, pderiv_X, Pi.single_apply]

/-- ambient divergence `Σ_c ∂_c E_a(x_c) = 0` -/
theorem E_div (a : Fin 3) : ∑ c : Fin 4, pderiv c (fE (K := K) a (X c)) = 0 := by
  refine Finset.sum_eq_zero fun c _ => ?_
  have h := E_killing (K := K) a c c
  have : (2 : Poly4 K) * pderiv c (fE a (X c)) = 0 := by rw [two_mul]; exact h
  exact (mul_eq_zero.mp this).resolve_left two_ne_zero

/-- normal term `Σ_{c,d} x_c x_d ∂_d E_a(x_c) = 0`, so the divergence on `S³` is `0` too -/
theorem E_normal (a : Fin 3) :
    ∑ c : Fin 4, ∑ d : Fin 4, X c * X d * pderiv d (fE a (X c)) = (0 : Poly4 K) := by
  fin_cases a <;>
  simp [fE, E1, E2, E3, Lg, Fin.sum_univ_four, pderiv_X, Pi.single_apply] <;> ring

theorem F_div (a : Fin 3) : ∑ c : Fin 4, pderiv c (fF (K := K) a (X c)) = 0 := by
  refine Finset.sum_eq_zero fun c _ => ?_
  have h := F_killing (K := K) a c c
  have : (2 : Poly4 K) * pderiv c (fF a (X c)) = 0 := by rw [two_mul]; exact h
  exact (mul_eq_zero.mp this).resolve_left two_ne_zero

theorem F_normal (a : Fin 3) :
    ∑ c : Fin 4, ∑ d : Fin 4, X c * X d * pderiv d (fF a (X c)) = (0 : Poly4 K) := by
  fin_cases a <;>
  simp [fF, F1, F2, F3, Lg, Fin.sum_univ_four, pderiv_X, Pi.single_apply] <;> ring

end Tangent

section Second

theorem F_casimir (f : Poly4 K) : F1 (F1 f) + F2 (F2 f) + F3 (F3 f) = sphLap f := by
  simp only [F1, F2, F3, Lg, sphLap, lap, euler, qq, Fin.sum_univ_four, map_add, map_sub,
    Derivation.leibniz, pderiv_X, smul_eq_mul, Pi.single_apply]
  simp only [pd_comm 1 0 f, pd_comm 2 0 f, pd_comm 3 0 f, pd_comm 2 1 f, pd_comm 3 1 f,
    pd_comm 3 2 f]
  simp
  ring

theorem F_bracket_12 (f : Poly4 K) : F1 (F2 f) - F2 (F1 f) = -(2 * F3 f) := by
  simp only [F1, F2, F3, Lg, map_add, map_sub, Derivation.leibniz, pderiv_X, smul_eq_mul,
    Pi.single_apply]
  simp only [pd_comm 1 0 f, pd_comm 2 0 f, pd_comm 3 0 f, pd_comm 2 1 f, pd_comm 3 1 f,
    pd_comm 3 2 f]
  simp
  ring

theorem F_bracket_23 (f : Poly4 K) : F2 (F3 f) - F3 (F2 f) = -(2 * F1 f) := by
  simp only [F1, F2, F3, Lg, map_add, map_sub, Derivation.leibniz, pderiv_X, smul_eq_mul,
    Pi.single_apply]
  simp only [pd_comm 1 0 f, pd_comm 2 0 f, pd_comm 3 0 f, pd_comm 2 1 f, pd_comm 3 1 f,
    pd_comm 3 2 f]
  simp
  ring

theorem F_bracket_31 (f : Poly4 K) : F3 (F1 f) - F1 (F3 f) = -(2 * F2 f) := by
  simp only [F1, F2, F3, Lg, map_add, map_sub, Derivation.leibniz, pderiv_X, smul_eq_mul,
    Pi.single_apply]
  simp only [pd_comm 1 0 f, pd_comm 2 0 f, pd_comm 3 0 f, pd_comm 2 1 f, pd_comm 3 1 f,
    pd_comm 3 2 f]
  simp
  ring

/-- the two frames commute -/
theorem EF_comm (a b : Fin 3) (f : Poly4 K) : fE a (fF b f) = fF b (fE a f) := by
  fin_cases a <;> fin_cases b <;>
  · simp only [fE, fF, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Fin.isValue, Fin.reduceFinMk,
      E1, E2, E3, F1, F2, F3, Lg, map_add, map_sub, Derivation.leibniz, pderiv_X,
      smul_eq_mul, Pi.single_apply]
    try simp only [pd_comm 1 0 f, pd_comm 2 0 f, pd_comm 3 0 f, pd_comm 2 1 f, pd_comm 3 1 f,
      pd_comm 3 2 f]
    try simp
    try ring

/-- Berger frame Laplacian: `F₂² + F₃² + s F₁² = Δ_{S³} + (s − 1) F₁²` (`s = t⁻²`). -/
theorem berger_frame (s : K) (f : Poly4 K) :
    F2 (F2 f) + F3 (F3 f) + C s * F1 (F1 f) = sphLap f + (C s - 1) * F1 (F1 f) := by
  rw [← F_casimir]; ring

end Second

end APEX.S3.Frame
