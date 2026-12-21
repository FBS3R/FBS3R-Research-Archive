import APEX.PXP.BalaDescentCuts
import APEX.PXP.TwoUpTwoDown

namespace APEX.PXP.BalaCutTransfer
open Complex PowerSeries APEX.PXP.Cantilever APEX.PXP.TwoUpTwoDown
open APEX.PXP.BalaDescentCuts

noncomputable def A : ℚ⟦X⟧ := C (1/2 : ℚ) * (cos ℚ + coshF) - 1
noncomputable def B : ℚ⟦X⟧ := C (1/2 : ℚ) * (sinhF - sin ℚ)
noncomputable def C₁ : ℚ⟦X⟧ := C (1/2 : ℚ) * (sinhF + sin ℚ)

theorem determinant_eq : (1+A)^2-B*C₁ = C (1/2 : ℚ) * beamDen := by
  apply φ_injective
  simp only [A, B, C₁, beamDen, map_pow, map_add, map_sub, map_mul, map_one, φ_C,
    φ_cos, φ_coshF, φ_sin, φ_sinhF]
  have H (z : ℂ⟦X⟧) : 1+(z-1)=z := by ring
  rw [H]
  rw [pow_two, one_eq_CE]
  exp_normalize

theorem transfer_eq_udEGF (x y : ℚ⟦X⟧)
    (hx : x = B - A*x - B*y) (hy : y = A - C₁*x - A*y) :
    x = udEGF := by
  have H := signed_path_elimination A B C₁ x y hx hy
  rw [determinant_eq, B] at H
  have K : x * beamDen = udNum := by
    have H' := congrArg (fun z : ℚ⟦X⟧ => C (2:ℚ) * z) H
    simpa [udNum, mul_comm, mul_left_comm, ← map_mul] using H'
  rw [udEGF, ← K, mul_assoc, PowerSeries.mul_inv_cancel _ beamDen_ne, mul_one]

private theorem coeff_even_sum (n : ℕ) :
    coeff n (PowerSeries.C (1/2 : ℚ) * (cos ℚ + coshF)) =
      (if n % 4 = 0 then 1 else 0) / (n.factorial : ℚ) := by
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  apply (algebraMap ℚ ℂ).injective
  rw [← coeff_map]
  simp only [map_mul, map_add, φ_C, φ_cos, φ_coshF]
  simp only [mul_add, C_CE]
  simp only [map_add, coeff_CE]
  obtain ⟨j,r,hr,rfl⟩ : ∃ j r, r < 4 ∧ n = 4*j+r :=
    ⟨n/4,n%4,Nat.mod_lt _ (by decide),(Nat.div_add_mod n 4).symm⟩
  simp only [pow_four_mul_add, p4e, p4f, I_pow_four, one_pow, map_div₀, map_natCast]
  field_simp
  interval_cases r <;> norm_num
  ring_nf
  rw [show I ^ 3 = -I by rw [pow_succ, I_sq]; ring]
  ring

theorem coeff_A_nonzero_degree (n : ℕ) (hn : n ≠ 0) :
    coeff n A = (if n % 4 = 0 then 1 else 0) / (n.factorial : ℚ) := by
  simpa [A, hn] using coeff_even_sum n

theorem coeff_A_zero : coeff 0 A = 0 := by
  rw [A, map_sub, coeff_even_sum]
  norm_num

theorem coeff_B_pattern (n : ℕ) :
    coeff n B = (if n % 4 = 3 then 1 else 0) / (n.factorial : ℚ) := by
  rw [B, coeff_C_mul, ← udNum, coeff_udNum]
  by_cases hn : n % 4 = 3 <;> simp [bS, hn]; ring

theorem coeff_C_pattern (n : ℕ) :
    coeff n C₁ = (if n % 4 = 1 then 1 else 0) / (n.factorial : ℚ) := by
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  apply (algebraMap ℚ ℂ).injective
  rw [← coeff_map]
  simp only [C₁, map_mul, map_add, φ_C, φ_sin, φ_sinhF]
  simp only [mul_add, C_CE]
  simp only [map_add, coeff_CE]
  obtain ⟨j,r,hr,rfl⟩ : ∃ j r, r < 4 ∧ n = 4*j+r :=
    ⟨n/4,n%4,Nat.mod_lt _ (by decide),(Nat.div_add_mod n 4).symm⟩
  simp only [pow_four_mul_add, p4e, p4f, I_pow_four, one_pow, map_div₀, map_natCast]
  field_simp
  interval_cases r <;> norm_num <;> ring_nf <;> simp only [I_sq, I_pow_four] <;> ring

#print axioms coeff_A_nonzero_degree
#print axioms coeff_A_zero
#print axioms coeff_B_pattern
#print axioms coeff_C_pattern
#print axioms determinant_eq
#print axioms transfer_eq_udEGF
end APEX.PXP.BalaCutTransfer
