import APEX.Transfer.UniversalLaw

/-!
# Closed-form generating functions of the second and third moments (universal class)

Setting of `APEX.Transfer.Universal` / `UniversalLaw`: any finite `Q`, relations `R`, `H`,
open chain `A_n = chainMat R H n`, `T0` the 0/1 matrix of `R`, `D(z) = det(1 - z T0)`
(`Dpol R = (T0 R).charpolyRev`), `Mpol R = 1 - z T0` over `ℤ[z]`, `adj = (Mpol R).adjugate`.

For a trajectory `β : Fin k → Q` put (polynomials in `ℤ[z]`)
* `lnum β = ∑_p [∀t, R p (β t)] · (1ᵀ adj)_p`, `(1ᵀ adj)_p = ∑_q adj q p`,
* `rnum β = ∑_q [∀t, R (β t) q] · (adj 1)_q`, `(adj 1)_q = ∑_p adj q p`.

**Main theorem** (`moment_gf_closed`). For `1 ≤ k ≤ 3`, as formal power series over `ℤ`,
`(∑ₙ Tr(A_n^k) zⁿ) · D(z)² = z · ∑_{β full} (D(z) + z·lnum β) · (D(z) + z·rnum β)`.

Equivalently `∑ₙ Tr(A_n^k) zⁿ = z ∑_β L_β(z) R_β(z)` with
`L_β(z) = 1 + z·1ᵀ(1 - zT0)⁻¹ c_β`, `R_β(z) = 1 + z·c'_βᵀ(1 - zT0)⁻¹ 1`.
Intermediate identities: `series_conv` (`∑ Tr zⁿ = z ∑_β Lβ(z) Rβ(z)`), `Lser_mul_D`,
`Rser_mul_D` (`(∑ᵢ 1ᵀT0^i zⁱ)·D = 1ᵀ adj(1 - zT0)` and the column version).
The ring (periodic) version is not included.
-/

namespace APEX.Transfer.UniversalLaw

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset PowerSeries
open APEX.Transfer.Universal
open scoped Matrix

variable {Q : Type*} [Fintype Q] [DecidableEq Q]
variable (R H : Q → Q → Prop) [DecidableRel R] [DecidableRel H]
variable {k : ℕ}

/-- `(1ᵀ adj(1 - zT0))_p`. -/
noncomputable def ladj (p : Q) : Polynomial ℤ := ∑ q, (Mpol R).adjugate q p
/-- `(adj(1 - zT0) 1)_q`. -/
noncomputable def radj (q : Q) : Polynomial ℤ := ∑ p, (Mpol R).adjugate q p

/-- Left numerator of a trajectory. -/
noncomputable def lnum (β : Traj Q k) : Polynomial ℤ :=
  ∑ p, if Compat R (cst p) β then ladj R p else 0
/-- Right numerator of a trajectory. -/
noncomputable def rnum (β : Traj Q k) : Polynomial ℤ :=
  ∑ q, if Compat R β (cst q) then radj R q else 0

lemma mulVec_Mser (v : Q → PowerSeries ℤ) (p : Q) :
    (Mser R *ᵥ v) p = v p - X * ∑ q, (if R p q then v q else 0) := by
  simp only [Matrix.mulVec, dotProduct, Mser, Mpol, RingHom.mapMatrix_apply, Matrix.map_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, T0, Matrix.of_apply, map_sub,
    smul_eq_mul, map_mul, sub_mul, sum_sub_distrib]
  congr 1
  · rw [sum_eq_single p]
    · simp
    · intro q _ hq; simp [Ne.symm hq]
    · simp
  · rw [mul_sum]
    refine sum_congr rfl (fun q _ => ?_)
    split_ifs <;> simp [Polynomial.coeToPowerSeries.ringHom_apply] <;> ring

lemma adj_Mser : (Mser R).adjugate = (φ).mapMatrix (Mpol R).adjugate := by
  rw [Mser, RingHom.map_adjugate]

/-- `(∑ᵢ (1ᵀT0^i)_q zⁱ) · D = (1ᵀ adj)_q`. -/
theorem Lser_mul_D (q : Q) :
    PowerSeries.mk (fun i => Lvec R i q) * (Dpol R : PowerSeries ℤ) = (ladj R q : PowerSeries ℤ) := by
  set v : Q → PowerSeries ℤ := fun q => PowerSeries.mk (fun i => Lvec R i q) with hv
  have h1 : v ᵥ* Mser R = fun _ => 1 := by
    funext q
    rw [vecMul_Mser]
    ext i
    cases i with
    | zero => simp [hv, Lvec]
    | succ i =>
      rw [map_sub, coeff_succ_X_mul, map_sum]
      simp only [hv, apply_ite (coeff i), coeff_mk, map_zero, Lvec, coeff_one]
      simp
  have key : (v ᵥ* Mser R) ᵥ* (Mser R).adjugate = (Mser R).det • v := by
    rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one]
  have hq := congrFun key q
  rw [h1, Pi.smul_apply, smul_eq_mul, det_Mser, adj_Mser] at hq
  rw [mul_comm, ← hq]
  simp only [Matrix.vecMul, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, one_mul, ladj]
  change _ = φ (∑ q', (Mpol R).adjugate q' q)
  rw [map_sum]

/-- `(∑ⱼ (T0^j 1)_p zʲ) · D = (adj 1)_p`. -/
theorem Rser_mul_D (p : Q) :
    PowerSeries.mk (fun j => Rvec R j p) * (Dpol R : PowerSeries ℤ) = (radj R p : PowerSeries ℤ) := by
  set v : Q → PowerSeries ℤ := fun q => PowerSeries.mk (fun j => Rvec R j q) with hv
  have h1 : Mser R *ᵥ v = fun _ => 1 := by
    funext p
    rw [mulVec_Mser]
    ext i
    cases i with
    | zero => simp [hv, Rvec]
    | succ i =>
      rw [map_sub, coeff_succ_X_mul, map_sum]
      simp only [hv, apply_ite (coeff i), coeff_mk, map_zero, Rvec, coeff_one]
      simp
  have key : (Mser R).adjugate *ᵥ (Mser R *ᵥ v) = (Mser R).det • v := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hp := congrFun key p
  rw [h1, Pi.smul_apply, smul_eq_mul, det_Mser, adj_Mser] at hp
  rw [mul_comm, ← hp]
  simp only [Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply, mul_one, radj]
  change _ = φ (∑ q', (Mpol R).adjugate p q')
  rw [map_sum]

lemma Lc_series (β : Traj Q k) : PowerSeries.mk (Lc R β) =
    1 + X * ∑ p, (if Compat R (cst p) β then PowerSeries.mk (fun i => Lvec R i p) else 0) := by
  ext i
  cases i with
  | zero => simp [Lc]
  | succ i =>
    rw [map_add, coeff_succ_X_mul, map_sum]
    simp [apply_ite (coeff i), Lc]

lemma Rc_series (β : Traj Q k) : PowerSeries.mk (Rc R β) =
    1 + X * ∑ q, (if Compat R β (cst q) then PowerSeries.mk (fun j => Rvec R j q) else 0) := by
  ext i
  cases i with
  | zero => simp [Rc]
  | succ i =>
    rw [map_add, coeff_succ_X_mul, map_sum]
    simp [apply_ite (coeff i), Rc]

/-- `L_β(z) · D(z) = D(z) + z · lnum β`. -/
theorem Lc_mul_D (β : Traj Q k) : PowerSeries.mk (Lc R β) * (Dpol R : PowerSeries ℤ) =
    ((Dpol R + Polynomial.X * lnum R β : Polynomial ℤ) : PowerSeries ℤ) := by
  rw [Lc_series, add_mul, one_mul, mul_assoc, sum_mul]
  simp only [ite_mul, zero_mul, Lser_mul_D]
  simp only [lnum, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_X]
  congr 2
  rw [show ((∑ p, if Compat R (cst p) β then ladj R p else 0 : Polynomial ℤ) : PowerSeries ℤ)
      = φ (∑ p, if Compat R (cst p) β then ladj R p else 0) from rfl, map_sum]
  refine sum_congr rfl (fun p _ => ?_)
  split_ifs <;> simp [Polynomial.coeToPowerSeries.ringHom_apply]

/-- `R_β(z) · D(z) = D(z) + z · rnum β`. -/
theorem Rc_mul_D (β : Traj Q k) : PowerSeries.mk (Rc R β) * (Dpol R : PowerSeries ℤ) =
    ((Dpol R + Polynomial.X * rnum R β : Polynomial ℤ) : PowerSeries ℤ) := by
  rw [Rc_series, add_mul, one_mul, mul_assoc, sum_mul]
  simp only [ite_mul, zero_mul, Rser_mul_D]
  simp only [rnum, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_X]
  congr 2
  rw [show ((∑ q, if Compat R β (cst q) then radj R q else 0 : Polynomial ℤ) : PowerSeries ℤ)
      = φ (∑ q, if Compat R β (cst q) then radj R q else 0) from rfl, map_sum]
  refine sum_congr rfl (fun q _ => ?_)
  split_ifs <;> simp [Polynomial.coeToPowerSeries.ringHom_apply]

/-- `∑ₙ Tr(A_n^k) zⁿ = z ∑_{β full} L_β(z) R_β(z)` for `1 ≤ k ≤ 3`. -/
theorem series_conv (hk1 : 1 ≤ k) (hk : k ≤ 3) :
    PowerSeries.mk (fun n => Matrix.trace (chainMat R H n ^ k)) =
      X * ∑ β ∈ Full Q H k, PowerSeries.mk (Lc R β) * PowerSeries.mk (Rc R β) := by
  ext n
  cases n with
  | zero => simp [trace_zero_chain R H hk1]
  | succ n =>
    rw [coeff_mk, coeff_succ_X_mul, map_sum, trace_low_moment R H hk1 hk]
    refine sum_congr rfl (fun β _ => ?_)
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (coeff i)
      (PowerSeries.mk (Lc R β)) * (coeff j) (PowerSeries.mk (Rc R β)))]
    simp

/-- **Closed-form moment generating function, `k = 1, 2, 3`.**
`(∑ₙ Tr(A_n^k) zⁿ) · D(z)² = z · ∑_{β full} (D(z) + z·lnum β)(D(z) + z·rnum β)`. -/
theorem moment_gf_closed (hk1 : 1 ≤ k) (hk : k ≤ 3) :
    PowerSeries.mk (fun n => Matrix.trace (chainMat R H n ^ k)) * (Dpol R : PowerSeries ℤ) ^ 2 =
      ((Polynomial.X * ∑ β ∈ Full Q H k,
        (Dpol R + Polynomial.X * lnum R β) * (Dpol R + Polynomial.X * rnum R β) :
          Polynomial ℤ) : PowerSeries ℤ) := by
  rw [series_conv R H hk1 hk, Polynomial.coe_mul, Polynomial.coe_X, mul_assoc, sum_mul]
  congr 1
  rw [show ((∑ β ∈ Full Q H k, (Dpol R + Polynomial.X * lnum R β) *
      (Dpol R + Polynomial.X * rnum R β) : Polynomial ℤ) : PowerSeries ℤ) =
      φ (∑ β ∈ Full Q H k, (Dpol R + Polynomial.X * lnum R β) *
      (Dpol R + Polynomial.X * rnum R β)) from rfl, map_sum]
  refine sum_congr rfl (fun β _ => ?_)
  rw [map_mul]
  change _ = ((Dpol R + Polynomial.X * lnum R β : Polynomial ℤ) : PowerSeries ℤ) *
    ((Dpol R + Polynomial.X * rnum R β : Polynomial ℤ) : PowerSeries ℤ)
  rw [← Lc_mul_D, ← Rc_mul_D]
  ring

/-- The second moment, in the same closed form (`k = 2`). -/
theorem second_moment_gf_closed :
    PowerSeries.mk (fun n => Matrix.trace (chainMat R H n ^ 2)) * (Dpol R : PowerSeries ℤ) ^ 2 =
      ((Polynomial.X * ∑ β ∈ Full Q H 2,
        (Dpol R + Polynomial.X * lnum R β) * (Dpol R + Polynomial.X * rnum R β) :
          Polynomial ℤ) : PowerSeries ℤ) :=
  moment_gf_closed R H (by norm_num) (by norm_num)

end APEX.Transfer.UniversalLaw

