import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Cyclic quantum speed limit for integer spectra (APEX-QI-8)

Setting.  A system whose energy levels are integer multiples of a quantum `ε`
(conformal scalar and Maxwell field on a round `S³` of radius `R`: `ε = ħc/R`; any
oscillator; any lattice clock) returns to its initial state after the revival time
`T = 2πħ/ε`.  We use units `ħ = ε = 1`, so `T = 2π`, and shift energies so that the
lowest occupied level is `≥ 0` (energies `E_k ∈ ℕ`).

A *cyclic computer with `N` steps* is a state `ψ = Σ c_k |E_k⟩` such that the `N`
equally spaced states `ψ, U ψ, …, U^{N-1} ψ`, `U = e^{-i H T/N}`, are mutually
orthogonal.  Mutual orthogonality is exactly the vanishing of the survival amplitudes
`Σ_k p_k e^{-2π i E_k j/N}` for `j = 1, …, N-1` (`p_k = |c_k|²`).

Theorems (standard axioms only):

* `residue_uniform` — orthogonality forces the energy distribution to be **exactly
  uniform on residues mod `N`**: `Σ_{E_k ≡ r} p_k = 1/N` for every `r < N`.
* `cyclic_speed_limit` — hence `⟨E⟩ ≥ (N-1)/2`: a cyclic computer needs mean energy at
  least `(N-1)ε/2`; equivalently at most `2⟨E⟩/ε + 1` orthogonal steps per revival.
* `cyclic_speed_limit_sharp` — the clock state `p_k = 1/N`, `E_k = k` (`k < N`) is a
  cyclic computer with `⟨E⟩ = (N-1)/2` exactly.
* `cyclic_steps_le` — the same bound read as a count: `N ≤ 2⟨E⟩ + 1`.
* `cyclic_steps_le_cutoff` — with all occupied levels `≤ n`: `N ≤ n + 1` (sharp).

Physics.  Margolus–Levitin (APEX-QI-6) gives only `N ≤ 4⟨E⟩` for one revival
(`N · π/2 ≤ 2π⟨E⟩`); the discrete Fourier argument here gives the sharp `2⟨E⟩ + 1`,
in agreement with the long-cycle remark of Margolus and Levitin (1998).  The
equality-forcing residue lemma is the elementary core; we found no formal proof.
-/

open Complex Finset
open scoped Real

namespace APEX.Quantum.CyclicSpeedLimit

/-- Character sum: for a primitive `N`-th root `ζ`, `Σ_{j<N} ζ^(m j)` is `N` if `N ∣ m`
and `0` otherwise. -/
theorem char_sum {N : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) (hN : N ≠ 0) (m : ℤ) :
    ∑ j ∈ range N, ζ ^ (m * (j : ℤ)) = if (N : ℤ) ∣ m then (N : ℂ) else 0 := by
  have hz : ζ ≠ 0 := hζ.ne_zero hN
  have hpow : ∀ j : ℕ, ζ ^ (m * (j : ℤ)) = (ζ ^ m) ^ j := fun j => by
    rw [zpow_mul, zpow_natCast]
  simp_rw [hpow]
  split_ifs with h
  · rw [(hζ.zpow_eq_one_iff_dvd m).2 h]; simp
  · have hne : ζ ^ m ≠ 1 := fun h' => h ((hζ.zpow_eq_one_iff_dvd m).1 h')
    rw [geom_sum_eq hne]
    have : (ζ ^ m) ^ N = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ.pow_eq_one,
        one_zpow]
    rw [this]; simp

/-- `N ∣ r - E ↔ E % N = r` for `r < N`. -/
theorem dvd_iff_mod {N r E : ℕ} (hr : r < N) :
    (N : ℤ) ∣ (r : ℤ) - (E : ℤ) ↔ E % N = r := by
  rw [← Int.modEq_iff_dvd, Int.natCast_modEq_iff]
  unfold Nat.ModEq
  rw [Nat.mod_eq_of_lt hr]

variable {ι : Type*} (s : Finset ι)

/-- Weight of the residue class `r` mod `N`. -/
noncomputable def q (N : ℕ) (p : ι → ℝ) (E : ι → ℕ) (r : ℕ) : ℝ :=
  ∑ k ∈ s with E k % N = r, p k

/-- The survival amplitude after `j` of `N` equal steps of one revival period. -/
noncomputable def amp (N : ℕ) (p : ι → ℝ) (E : ι → ℕ) (j : ℕ) : ℂ :=
  ∑ k ∈ s, (p k : ℂ) * exp (-(2 * π * (E k : ℝ) * (j : ℝ) / N : ℝ) * I)

theorem amp_eq {N : ℕ} (p : ι → ℝ) (E : ι → ℕ) (j : ℕ) :
    amp s N p E j =
      ∑ k ∈ s, (p k : ℂ) * exp (2 * π * I / N) ^ (-((E k : ℤ) * (j : ℤ))) := by
  unfold amp
  refine sum_congr rfl fun k _ => ?_
  congr 1
  rw [← exp_int_mul]
  congr 1
  push_cast
  ring

/-- **Residue lemma.** If the `N` states of a cyclic computer are mutually orthogonal,
the energy distribution is exactly uniform on residues mod `N`. -/
theorem residue_uniform {N : ℕ} (hN : N ≠ 0) (p : ι → ℝ) (E : ι → ℕ)
    (hsum : ∑ k ∈ s, p k = 1)
    (horth : ∀ j, 1 ≤ j → j < N → amp s N p E j = 0) {r : ℕ} (hr : r < N) :
    q s N p E r = 1 / N := by
  set ζ : ℂ := exp (2 * π * I / N)
  have hζ : IsPrimitiveRoot ζ N := isPrimitiveRoot_exp N hN
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  -- Fourier inversion at `r`
  have key : ∑ j ∈ range N, ζ ^ ((r : ℤ) * (j : ℤ)) * amp s N p E j = 1 := by
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rw [sum_range_succ']
    have h0 : amp s (M + 1) p E 0 = 1 := by
      unfold amp; simp [← ofReal_sum, hsum]
    rw [sum_eq_zero fun j hj => by
      rw [horth (j + 1) (by omega) (by simpa using hj), mul_zero]]
    simp [h0]
  have swap : ∑ j ∈ range N, ζ ^ ((r : ℤ) * (j : ℤ)) * amp s N p E j =
      ∑ k ∈ s, (p k : ℂ) * ∑ j ∈ range N, ζ ^ (((r : ℤ) - (E k : ℤ)) * (j : ℤ)) := by
    simp_rw [amp_eq, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
    have hz : ζ ≠ 0 := hζ.ne_zero hN
    rw [mul_left_comm, ← zpow_add₀ hz]
    congr 2; ring
  simp_rw [char_sum hζ hN, dvd_iff_mod hr] at swap
  rw [swap] at key
  have hq : ((q s N p E r : ℝ) : ℂ) * N = 1 := by
    rw [← key, q, ofReal_sum, sum_mul, sum_filter]
    refine sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  have : ((q s N p E r : ℝ) : ℂ) = ((1 / (N : ℝ) : ℝ) : ℂ) := by
    push_cast; field_simp; exact hq
  exact Complex.ofReal_injective this

/-- **Cyclic speed limit.** A cyclic computer with `N` mutually orthogonal steps per
revival has mean energy `⟨E⟩ ≥ (N - 1)/2` (units of the level spacing). -/
theorem cyclic_speed_limit {N : ℕ} (hN : N ≠ 0) (p : ι → ℝ) (E : ι → ℕ)
    (hp : ∀ k ∈ s, 0 ≤ p k) (hsum : ∑ k ∈ s, p k = 1)
    (horth : ∀ j, 1 ≤ j → j < N → amp s N p E j = 0) :
    ((N : ℝ) - 1) / 2 ≤ ∑ k ∈ s, p k * E k := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  -- `E_k ≥ E_k mod N`
  have h1 : ∑ k ∈ s, p k * ((E k % N : ℕ) : ℝ) ≤ ∑ k ∈ s, p k * E k :=
    sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
      (by exact_mod_cast Nat.mod_le _ _) (hp k hk)
  -- group by residues
  have h2 : ∑ k ∈ s, p k * ((E k % N : ℕ) : ℝ) =
      ∑ r ∈ range N, (r : ℝ) * q s N p E r := by
    rw [← sum_fiberwise_of_maps_to (g := fun k => E k % N) (t := range N)
      (fun k _ => mem_range.2 (Nat.mod_lt _ (Nat.pos_of_ne_zero hN)))]
    refine sum_congr rfl fun r _ => ?_
    rw [q, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [(mem_filter.1 hk).2]; ring
  have h3 : ∑ r ∈ range N, (r : ℝ) * q s N p E r = ∑ r ∈ range N, (r : ℝ) * (1 / N) :=
    sum_congr rfl fun r hr =>
      by rw [residue_uniform s hN p E hsum horth (mem_range.1 hr)]
  have h4 : ∑ r ∈ range N, (r : ℝ) * (1 / N) = ((N : ℝ) - 1) / 2 := by
    rw [← sum_mul]
    have h5 : (∑ i ∈ range N, (i : ℝ)) * 2 = N * ((N : ℝ) - 1) := by
      have := sum_range_id_mul_two N
      have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hN)]; simp
      rw [← hcast, ← Nat.cast_mul, ← this]; push_cast; ring
    field_simp
    linarith
  linarith

/-- Count form: at most `2⟨E⟩ + 1` mutually orthogonal equally spaced steps per revival. -/
theorem cyclic_steps_le {N : ℕ} (hN : N ≠ 0) (p : ι → ℝ) (E : ι → ℕ)
    (hp : ∀ k ∈ s, 0 ≤ p k) (hsum : ∑ k ∈ s, p k = 1)
    (horth : ∀ j, 1 ≤ j → j < N → amp s N p E j = 0) :
    (N : ℝ) ≤ 2 * (∑ k ∈ s, p k * E k) + 1 := by
  have := cyclic_speed_limit s hN p E hp hsum horth
  linarith

/-- **Sharpness.** The clock state `p_k = 1/N`, `E_k = k` (`k < N`) is a cyclic computer
with exactly `N` orthogonal steps and `⟨E⟩ = (N-1)/2`. -/
theorem cyclic_speed_limit_sharp {N : ℕ} (hN : N ≠ 0) :
    (∀ j, 1 ≤ j → j < N → amp (range N) N (fun _ => 1 / (N : ℝ)) (fun k => k) j = 0) ∧
      ∑ k ∈ range N, (1 / (N : ℝ)) * k = ((N : ℝ) - 1) / 2 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  constructor
  · intro j hj1 hjN
    set ζ : ℂ := exp (2 * π * I / N)
    have hζ : IsPrimitiveRoot ζ N := isPrimitiveRoot_exp N hN
    rw [amp_eq]
    have : ∑ k ∈ range N, (((1 / (N : ℝ)) : ℝ) : ℂ) * ζ ^ (-((k : ℤ) * (j : ℤ))) =
        ((1 / (N : ℝ) : ℝ) : ℂ) * ∑ k ∈ range N, ζ ^ ((-(j : ℤ)) * (k : ℤ)) := by
      rw [mul_sum]; refine sum_congr rfl fun k _ => by congr 2; ring
    rw [this, char_sum hζ hN]
    have hnd : ¬ (N : ℤ) ∣ -(j : ℤ) := by
      rw [Int.dvd_neg]
      intro h
      have := Int.le_of_dvd (by omega) h
      omega
    simp [hnd]
  · rw [← mul_sum]
    have h5 : (∑ i ∈ range N, (i : ℝ)) * 2 = N * ((N : ℝ) - 1) := by
      have := sum_range_id_mul_two N
      have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.2 hN)]; simp
      rw [← hcast, ← Nat.cast_mul, ← this]; push_cast; ring
    field_simp
    linarith

/-- **Hard energy cut-off.** If every occupied level satisfies `E_k ≤ n`, a cyclic
computer has at most `n + 1` steps per revival (every residue class mod `N` must be
occupied). For a field on `S³` with at most `n` quanta this gives `N ≤ n + 1`. -/
theorem cyclic_steps_le_cutoff {N n : ℕ} (hN : N ≠ 0) (p : ι → ℝ) (E : ι → ℕ)
    (hsum : ∑ k ∈ s, p k = 1)
    (horth : ∀ j, 1 ≤ j → j < N → amp s N p E j = 0) (hcut : ∀ k ∈ s, E k ≤ n) :
    N ≤ n + 1 := by
  have hq := residue_uniform s hN p E hsum horth (r := N - 1) (by omega)
  have hpos : q s N p E (N - 1) ≠ 0 := by
    rw [hq]; have : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
    positivity
  obtain ⟨k, hk, hkp⟩ := exists_ne_zero_of_sum_ne_zero hpos
  have hkr := (mem_filter.1 hk).2
  have h1 : N - 1 ≤ E k := hkr ▸ Nat.mod_le _ _
  have h2 := hcut k (mem_filter.1 hk).1
  omega

/-! ### General spectra: the dual-certificate reduction

For an arbitrary nonnegative spectrum, `N` equally spaced mutually orthogonal states
with step `τ` mean `Σ_k p_k e^{-i E_k j τ} = 0` for `j = 1, …, N-1`.  Any trigonometric
polynomial `f(x) = c₀ + Σ_{j=1}^{N-1} (a_j cos jx + b_j sin jx)` with `f(x) ≤ x` on
`[0, ∞)` is a certificate: it forces `τ ⟨E⟩ ≥ c₀`.  (`N = 2`, `f = π/2 - (π/2)cos x - sin x`
is Margolus–Levitin.) We conjecture (numerically verified for `N ≤ 12`, see the README)
that the Hermite interpolant at `2πk/N` is such a certificate with `c₀ = π(N-1)/N`. -/

/-- **Dual certificate ⇒ `N`-state speed limit** (arbitrary real spectrum `E ≥ 0`). -/
theorem nstep_of_certificate {N : ℕ} (p E : ι → ℝ) {τ : ℝ} (hτ : 0 ≤ τ)
    (hp : ∀ k ∈ s, 0 ≤ p k) (hsum : ∑ k ∈ s, p k = 1) (hE : ∀ k ∈ s, 0 ≤ E k)
    (c₀ : ℝ) (a b : ℕ → ℝ)
    (hf : ∀ x : ℝ, 0 ≤ x →
      c₀ + ∑ j ∈ Icc 1 (N - 1), (a j * Real.cos (j * x) + b j * Real.sin (j * x)) ≤ x)
    (horth : ∀ j, 1 ≤ j → j < N →
      ∑ k ∈ s, (p k : ℂ) * exp (((-(j * (E k * τ)) : ℝ) : ℂ) * I) = 0) :
    c₀ ≤ τ * ∑ k ∈ s, p k * E k := by
  have hcos : ∀ j ∈ Icc 1 (N - 1), ∑ k ∈ s, p k * Real.cos (j * (E k * τ)) = 0 := by
    intro j hj
    have hj' := mem_Icc.1 hj
    have h := congrArg Complex.re (horth j hj'.1 (by omega))
    simpa only [re_sum, re_ofReal_mul, exp_ofReal_mul_I_re, Real.cos_neg, zero_re] using h
  have hsin : ∀ j ∈ Icc 1 (N - 1), ∑ k ∈ s, p k * Real.sin (j * (E k * τ)) = 0 := by
    intro j hj
    have hj' := mem_Icc.1 hj
    have h := congrArg Complex.im (horth j hj'.1 (by omega))
    simpa only [im_sum, im_ofReal_mul, exp_ofReal_mul_I_im, Real.sin_neg, zero_im,
      mul_neg, sum_neg_distrib, neg_eq_zero] using h
  have hle : ∑ k ∈ s, p k * (c₀ + ∑ j ∈ Icc 1 (N - 1),
      (a j * Real.cos (j * (E k * τ)) + b j * Real.sin (j * (E k * τ)))) ≤
      ∑ k ∈ s, p k * (E k * τ) :=
    sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
      (hf _ (mul_nonneg (hE k hk) hτ)) (hp k hk)
  have hexp : ∑ k ∈ s, p k * (c₀ + ∑ j ∈ Icc 1 (N - 1),
      (a j * Real.cos (j * (E k * τ)) + b j * Real.sin (j * (E k * τ)))) =
      c₀ * ∑ k ∈ s, p k + ∑ j ∈ Icc 1 (N - 1),
        (a j * ∑ k ∈ s, p k * Real.cos (j * (E k * τ)) +
          b j * ∑ k ∈ s, p k * Real.sin (j * (E k * τ))) := by
    rw [sum_congr rfl fun k _ => by rw [mul_add, mul_sum], sum_add_distrib,
      sum_comm (s := s), ← sum_mul, mul_comm]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by ring
  rw [hexp, hsum, sum_eq_zero fun j hj => by rw [hcos j hj, hsin j hj]; ring] at hle
  have : ∑ k ∈ s, p k * (E k * τ) = τ * ∑ k ∈ s, p k * E k := by
    rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
  linarith

end APEX.Quantum.CyclicSpeedLimit
