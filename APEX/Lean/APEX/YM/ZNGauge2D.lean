import APEX.YM.SpectralGap
import APEX.YM.BlockGap
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Algebra.Group.AddChar
import Mathlib.Data.ZMod.Basic

/-!
# `Z_N` lattice gauge theory in `1+1` dimensions: a derived transfer-matrix gap

**Scope (read first).** This is a *2D abelian discrete-group* lattice gauge model at *fixed*
coupling. It is **not** 4D `SU(2)`/`SU(3)` Yang–Mills, and **nothing here is a continuum-limit
statement** (the lattice spacing never appears; the gap is in lattice units, at fixed `β`).
Its purpose is to show that the abstract bridges of `APEX.YM.SpectralGap` and
`APEX.YM.BlockGap` are non-vacuous on a genuine gauge model: every precondition (symmetry,
`T Ω = Ω`, spectrum of `T` on `Ω^⊥` in `[0, ρ]`, `ρ < 1`, generator bound) is *derived* from
the model, none is assumed.

**Model.** Gauge group `Z_N` (`ZMod N`), spatial chain with link set `ι` (`L = |ι|` links),
time direction discrete. Plaquette weight `w : ZMod N → ℝ`, positive and even (`IsWeight`);
the Wilson weight `w_β(n) = exp(β cos(2πn/N))` is `wilson β`. In temporal gauge (all temporal
links `= 0`) the plaquette at spatial link `i` between times `t, t+1` is `U_i(t+1) − U_i(t)`,
so the Boltzmann weight is `∏_t ∏_i w(U_i(t+1) − U_i(t))` and the transfer matrix is the
kernel `K(x,y) = ∏_i w(x_i − y_i)/ŵ(0)` on `ℓ²((ZMod N)^ι)` (`T`, `kern`); i.e. the tensor
power of the single-link circulant. (This identification is the *definition* of `T` here; the
partition-function bookkeeping is not formalised.) It is the same for open and periodic BC;
BC only change the residual gauge group.

## Results
* Characters: `eN j = exp(2πi j/N)` is an additive character (`eChar`), `eN_re`
  (`Re = cos(2πj/N)`), orthogonality `sum_eN_mul`.
* (1) Circulant diagonalisation: `ŵ(k) = Σ_n w(n) cos(2πkn/N)` (`what`, `what_eq_cos`); for even
  `w` the complex Fourier sum is real (`whatC_eq`); product characters `χ_k` are eigenvectors,
  `T χ_k = (∏_i ŵ(k_i)/ŵ(0)) χ_k` (`T_chi`); they form an orthonormal basis after normalisation
  (`inner_chi`, `orthonormal_bvec`, `charBasis`); `T` is symmetric (`T_isSymmetric`),
  `T Ω = Ω` for the constant vector `Ω` (`T_Omega`).
* (2) Strict single-factor gap: `|ŵ(k)| < ŵ(0)` for `k ≠ 0` (`abs_what_lt`, strict triangle
  inequality using `w > 0`); `ρ(w) = max_{k≠0} |ŵ(k)|/ŵ(0) < 1` (`rho`, `rho_lt_one`).
* (3) Uniformity in `L`: for every link set `ι`, `‖Tψ‖ ≤ ρ‖ψ‖` and `|Re⟪ψ,Tψ⟫| ≤ ρ‖ψ‖²` for
  `ψ ⊥ Ω` (`norm_T_le`, `re_inner_T_le`), and for `N ≥ 2`, `ι ≠ ∅` the value `ρ` is attained
  on `Ω^⊥` (`norm_T_sharp`): the norm of `T|_{Ω^⊥}` is *exactly* the single-plaquette `ρ(w)`,
  independent of `L`. This is on the **full temporal-gauge space** (all charge sectors).
  Sectors: `T` commutes with all translations, hence with every residual gauge transformation
  (`T_translate`, `T_preserves_invariant`), so the gauge-invariant (zero-charge) sector is `T`-invariant and
  inherits the bound (charged sectors are not formalised) (its own gap can only be larger). Open BC: the gauge-invariant sector is
  trivial (constants only; `gaugeOpen_surjective`, `openBC_invariant_const`). Periodic BC: the
  holonomy `Σ U_i` is gauge invariant (`holonomy_gauge_invariant`), the holonomy characters are
  gauge invariant (`chi_const_gauge_invariant`) with eigenvalues `λ(q)^L` (`chi_const`,
  `lamG_const`). (We do *not* prove that holonomy characters span the periodic gauge-invariant
  sector.)
* (4) Rates: `Δ(w) = −log ρ(w)` (`gapRate`), `ρ ≤ e^{−Δ}` (`rho_le_exp_neg_gapRate`),
  `ρ > 0 ⇒ Δ > 0 ∧ e^{−Δ} = ρ` (`gapRate_pos`), always some `Δ > 0` with `ρ ≤ e^{−Δ}`
  (`exists_gap`). Bridges: `eigen_perp_bound` (eigenvalues on `Ω^⊥` in `[0, ρ]` when `ŵ ≥ 0`,
  the `hspec` of `APEX.YM.transfer_bound`), `transfer_decay`
  (`Re⟪ψ,Tⁿψ⟫ ≤ ρⁿ‖ψ‖² ≤ e^{−nΔ}‖ψ‖²` via `APEX.YM.transfer_bound`), `generator_gap`
  (`Re⟪(I−T)ψ,ψ⟫ ≥ (1−ρ)‖ψ‖²`, `1 − ρ > 0`) and `transfer_of_generator` (via
  `APEX.YM.BlockGap.transfer_of_generator_bound`).
* (5) Positivity for the Wilson weight: `ŵ_β(k) ≥ 0` for `β ≥ 0` and all `N`, `k`
  (`wilson_what_nonneg`), from `exp(βc) = Σ β^m c^m/m!` and nonnegativity of the Fourier
  coefficients of `cos^m` (`cos_pow_fourier_nonneg`, a binomial expansion). Hence
  `transfer_decay` applies to `wilson β`, `β ≥ 0`.

Not done: the partition function / Osterwalder–Schrader reconstruction for this model is not
formalised (the transfer kernel is taken as the definition); no strict positivity `ρ > 0` for
the Wilson weight; no explicit Bessel-function formula; nothing about non-abelian groups,
higher dimensions or `β → ∞` / continuum limits.
-/

open scoped InnerProductSpace ComplexConjugate
open Complex (I)

namespace APEX.YM.ZNGauge2D

set_option linter.unusedSectionVars false

variable {N : ℕ} [NeZero N]

/-! ## Characters of `ZMod N` -/

/-- `e(j) = exp(2πi j/N)`. -/
noncomputable def eN (j : ZMod N) : ℂ := Complex.exp (2 * Real.pi * I * j.val / N)

lemma eN_natCast (m : ℕ) : eN (m : ZMod N) = Complex.exp (2 * Real.pi * I * m / N) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  unfold eN
  rw [ZMod.val_natCast]
  have key : ((m : ℕ) : ℂ) = (N : ℂ) * ((m / N : ℕ) : ℂ) + ((m % N : ℕ) : ℂ) := by
    exact_mod_cast (Nat.div_add_mod m N).symm
  rw [key, show 2 * (Real.pi : ℂ) * I * ((N : ℂ) * ((m / N : ℕ) : ℂ) + ((m % N : ℕ) : ℂ)) / N =
      ((m / N : ℕ) : ℂ) * (2 * Real.pi * I) + 2 * Real.pi * I * ((m % N : ℕ) : ℂ) / N by
      field_simp, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul]

@[simp] lemma eN_zero : eN (0 : ZMod N) = 1 := by simp [eN]

lemma eN_add (a b : ZMod N) : eN (a + b) = eN a * eN b := by
  have ha := ZMod.natCast_zmod_val a
  have hb := ZMod.natCast_zmod_val b
  calc eN (a + b) = eN (((a.val + b.val : ℕ)) : ZMod N) := by rw [Nat.cast_add, ha, hb]
    _ = eN ((a.val : ℕ) : ZMod N) * eN ((b.val : ℕ) : ZMod N) := by
        rw [eN_natCast, eN_natCast, eN_natCast, ← Complex.exp_add]
        congr 1; push_cast; ring
    _ = eN a * eN b := by rw [ha, hb]

/-- `eN` as an additive character. -/
noncomputable def eChar : AddChar (ZMod N) ℂ where
  toFun := eN
  map_zero_eq_one' := eN_zero
  map_add_eq_mul' := eN_add

lemma eChar_apply (j : ZMod N) : eChar j = eN j := rfl

lemma eN_eq (j : ZMod N) : eN j = Complex.exp (((2 * Real.pi * j.val / N : ℝ) : ℂ) * I) := by
  unfold eN; congr 1; push_cast; ring

lemma norm_eN (j : ZMod N) : ‖eN j‖ = 1 := by
  rw [eN_eq]; exact Complex.norm_exp_ofReal_mul_I _

/-- `Re e(j) = cos(2π j/N)` (with `j` represented by `j.val ∈ [0, N)`). -/
lemma eN_re (j : ZMod N) : (eN j).re = Real.cos (2 * Real.pi * j.val / N) := by
  rw [eN_eq]; exact Complex.exp_ofReal_mul_I_re _

lemma eN_neg (a : ZMod N) : eN (-a) = conj (eN a) := by
  rw [← eChar_apply, ← eChar_apply]; exact AddChar.map_neg_eq_conj eChar a

lemma eN_ne_one {a : ZMod N} (ha : a ≠ 0) : eN a ≠ 1 := by
  intro h
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hπ : (2 * Real.pi * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [eN, Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  have h1 := (div_eq_iff hN).mp hn
  have h2 : (a.val : ℂ) = n * N := mul_left_cancel₀ hπ (by rw [h1]; ring)
  have h3 : (a.val : ℤ) = n * N := by exact_mod_cast h2
  have hlt := ZMod.val_lt a
  have hne : a.val ≠ 0 := fun h0 => ha ((ZMod.val_eq_zero a).mp h0)
  have hNpos : (0 : ℤ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  rcases le_or_gt n 0 with hn0 | hn0
  · have : (a.val : ℤ) ≤ 0 := by rw [h3]; nlinarith
    omega
  · have : (N : ℤ) ≤ a.val := by rw [h3]; nlinarith
    omega

lemma re_eN_lt_one {a : ZMod N} (ha : a ≠ 0) : (eN a).re < 1 := by
  have hn := norm_eN a
  have hle : (eN a).re ≤ 1 := (Complex.re_le_norm _).trans hn.le
  refine lt_of_le_of_ne hle fun h => eN_ne_one ha ?_
  have h2 : Complex.normSq (eN a) = 1 := by rw [Complex.normSq_eq_norm_sq, hn]; norm_num
  rw [Complex.normSq_apply, h] at h2
  have him : (eN a).im = 0 := by nlinarith
  exact Complex.ext h (by simp [him])

lemma abs_re_eN_le (a : ZMod N) : |(eN a).re| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans (norm_eN a).le

/-- Orthogonality: `Σ_t e(a t) = N` if `a = 0`, else `0`. -/
lemma sum_eN_mul (a : ZMod N) : ∑ t, eN (a * t) = if a = 0 then (N : ℂ) else 0 := by
  split_ifs with ha
  · simp [ha, ZMod.card]
  · have h : eN a * ∑ t, eN (a * t) = ∑ t, eN (a * t) := by
      rw [Finset.mul_sum]
      exact Fintype.sum_equiv (Equiv.addRight 1) _ _ fun t => by
        simp [mul_add, eN_add, mul_comm]
    have h2 : (eN a - 1) * ∑ t, eN (a * t) = 0 := by rw [sub_mul, h]; ring
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact absurd (sub_eq_zero.mp h3) (eN_ne_one ha)
    · exact h3

lemma eN_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod N) :
    eN (∑ i ∈ s, f i) = ∏ i ∈ s, eN (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, eN_add, ih]

/-! ## The single-plaquette weight and its Fourier transform -/

/-- A plaquette weight: positive and even. -/
structure IsWeight (w : ZMod N → ℝ) : Prop where
  pos : ∀ n, 0 < w n
  even : ∀ n, w (-n) = w n

/-- Fourier transform `ŵ(k) = Σ_n w(n) cos(2π k n / N)` (see `what_eq_cos`). -/
noncomputable def what (w : ZMod N → ℝ) (k : ZMod N) : ℝ := ∑ n, w n * (eN (k * n)).re

lemma what_eq_cos (w : ZMod N → ℝ) (k : ZMod N) :
    what w k = ∑ n, w n * Real.cos (2 * Real.pi * (k * n).val / N) := by
  simp only [what, eN_re]

lemma what_zero (w : ZMod N → ℝ) : what w 0 = ∑ n, w n := by simp [what]

lemma what_zero_pos {w : ZMod N → ℝ} (hw : IsWeight w) : 0 < what w 0 := by
  rw [what_zero]; exact Finset.sum_pos (fun n _ => hw.pos n) Finset.univ_nonempty

/-- For an even weight the complex Fourier sum is real and equals `ŵ(k)`. -/
lemma whatC_eq {w : ZMod N → ℝ} (hw : ∀ n, w (-n) = w n) (k : ZMod N) :
    ∑ n, (w n : ℂ) * eN (-(k * n)) = (what w k : ℂ) := by
  have h1 : ∑ n, (w n : ℂ) * eN (-(k * n)) = ∑ n, (w n : ℂ) * eN (k * n) :=
    Fintype.sum_equiv (Equiv.neg _) _ _ fun n => by simp [hw, mul_neg]
  have h2 : ∑ n, (w n : ℂ) * eN (-(k * n)) = ∑ n, (w n : ℂ) * conj (eN (k * n)) := by
    simp only [eN_neg]
  calc ∑ n, (w n : ℂ) * eN (-(k * n))
      = ((∑ n, (w n : ℂ) * eN (k * n)) + ∑ n, (w n : ℂ) * conj (eN (k * n))) / 2 := by
        rw [← h1, ← h2]; ring
    _ = (what w k : ℂ) := by
        rw [← Finset.sum_add_distrib, Finset.sum_div, what]
        push_cast
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [← mul_add, Complex.add_conj]; push_cast; ring

/-- **Strict gap of the single factor.** For a positive even weight and `k ≠ 0`,
`|ŵ(k)| < ŵ(0)`. -/
theorem abs_what_lt {w : ZMod N → ℝ} (hw : IsWeight w) {k : ZMod N} (hk : k ≠ 0) :
    |what w k| < what w 0 := by
  rw [what_zero, abs_lt]
  constructor
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_lt_sum (fun n _ => ?_) ⟨0, Finset.mem_univ _, ?_⟩
    · have := abs_re_eN_le (k * n); have := hw.pos n
      have := neg_abs_le (eN (k * n)).re
      nlinarith
    · have := hw.pos 0; simp; linarith
  · refine Finset.sum_lt_sum (fun n _ => ?_) ⟨1, Finset.mem_univ _, ?_⟩
    · have := abs_re_eN_le (k * n); have := hw.pos n
      have := le_abs_self (eN (k * n)).re
      nlinarith
    · rw [mul_one]
      exact mul_lt_of_lt_one_right (hw.pos 1) (re_eN_lt_one hk)

/-- Normalised single-factor eigenvalue `λ(k) = ŵ(k)/ŵ(0)`. -/
noncomputable def lam1 (w : ZMod N → ℝ) (k : ZMod N) : ℝ := what w k / what w 0

/-- `ρ(w) = max_{k ≠ 0} |ŵ(k)| / ŵ(0)` (`= 0` if `N = 1`). -/
noncomputable def rho (w : ZMod N → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun k : ZMod N => if k = 0 then 0 else |what w k| / what w 0)

lemma rho_nonneg (w : ZMod N → ℝ) : 0 ≤ rho w := by
  unfold rho
  refine le_trans (le_of_eq ?_) (Finset.le_sup' _ (Finset.mem_univ 0))
  simp

lemma abs_lam1_le_rho {w : ZMod N → ℝ} (hw : IsWeight w) {k : ZMod N} (hk : k ≠ 0) :
    |lam1 w k| ≤ rho w := by
  have := Finset.le_sup' (fun k : ZMod N => if k = 0 then 0 else |what w k| / what w 0)
    (Finset.mem_univ k)
  simp only [if_neg hk] at this
  rw [lam1, abs_div, abs_of_pos (what_zero_pos hw)]; exact this

lemma rho_lt_one {w : ZMod N → ℝ} (hw : IsWeight w) : rho w < 1 := by
  unfold rho
  rw [Finset.sup'_lt_iff]
  intro k _
  split_ifs with hk
  · exact one_pos
  · rw [div_lt_one (what_zero_pos hw)]; exact abs_what_lt hw hk

lemma lam1_zero {w : ZMod N → ℝ} (hw : IsWeight w) : lam1 w 0 = 1 :=
  div_self (what_zero_pos hw).ne'

lemma abs_lam1_le_one {w : ZMod N → ℝ} (hw : IsWeight w) (k : ZMod N) : |lam1 w k| ≤ 1 := by
  by_cases hk : k = 0
  · rw [hk, lam1_zero hw]; simp
  · exact (abs_lam1_le_rho hw hk).trans (rho_lt_one hw).le

/-- The physical gap `Δ(w) = −log ρ(w)`. -/
noncomputable def gapRate (w : ZMod N → ℝ) : ℝ := -Real.log (rho w)

lemma rho_le_exp_neg_gapRate (w : ZMod N → ℝ) : rho w ≤ Real.exp (-gapRate w) := by
  unfold gapRate
  rw [neg_neg]
  rcases (rho_nonneg w).lt_or_eq with h | h
  · rw [Real.exp_log h]
  · rw [← h]; exact (Real.exp_pos _).le

theorem gapRate_pos {w : ZMod N → ℝ} (hw : IsWeight w) (hρ : 0 < rho w) :
    0 < gapRate w ∧ Real.exp (-gapRate w) = rho w := by
  unfold gapRate
  refine ⟨neg_pos.mpr (Real.log_neg hρ (rho_lt_one hw)), ?_⟩
  rw [neg_neg, Real.exp_log hρ]

theorem exists_gap {w : ZMod N → ℝ} (hw : IsWeight w) :
    ∃ Δ : ℝ, 0 < Δ ∧ rho w ≤ Real.exp (-Δ) := by
  rcases (rho_nonneg w).lt_or_eq with h | h
  · exact ⟨gapRate w, (gapRate_pos hw h).1, rho_le_exp_neg_gapRate w⟩
  · exact ⟨1, one_pos, by rw [← h]; exact (Real.exp_pos _).le⟩

/-! ## The transfer matrix on `L` spatial links -/

section Transfer

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Eigenvalue of the product transfer matrix on the character `k : ι → ZMod N`. -/
noncomputable def lamG (w : ZMod N → ℝ) (k : ι → ZMod N) : ℝ := ∏ i, lam1 w (k i)

lemma lamG_zero {w : ZMod N → ℝ} (hw : IsWeight w) : lamG (ι := ι) w 0 = 1 := by
  simp [lamG, lam1_zero hw]

/-- **Uniformity in `L`.** For `k ≠ 0`, `|λ(k)| ≤ ρ(w)` whatever the number of links. -/
theorem abs_lamG_le {w : ZMod N → ℝ} (hw : IsWeight w) {k : ι → ZMod N} (hk : k ≠ 0) :
    |lamG w k| ≤ rho w := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hk
  unfold lamG
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), abs_mul, Finset.abs_prod]
  have h1 : ∏ i ∈ Finset.univ.erase j, |lam1 w (k i)| ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => abs_nonneg _) (fun i _ => abs_lam1_le_one hw _)
  have h2 := abs_lam1_le_rho hw hj
  calc |lam1 w (k j)| * ∏ i ∈ Finset.univ.erase j, |lam1 w (k i)| ≤ |lam1 w (k j)| * 1 :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ ≤ rho w := by rw [mul_one]; exact h2

/-- Hilbert space of the temporal-gauge chain: `ℓ²((ZMod N)^ι)`. -/
abbrev Hsp (N : ℕ) (ι : Type*) [Fintype ι] := EuclideanSpace ℂ (ι → ZMod N)

/-- Normalised temporal-gauge transfer kernel: `K(x,y) = ∏_i w(x_i − y_i)/ŵ(0)`. -/
noncomputable def kern (w : ZMod N → ℝ) (x y : ι → ZMod N) : ℝ :=
  ∏ i, (w (x i - y i) / what w 0)

lemma kern_symm {w : ZMod N → ℝ} (hw : IsWeight w) (x y : ι → ZMod N) :
    kern w x y = kern w y x := by
  unfold kern
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← neg_sub, hw.even]

lemma kern_translate (w : ZMod N → ℝ) (x y g : ι → ZMod N) :
    kern w (x + g) (y + g) = kern w x y := by
  unfold kern
  refine Finset.prod_congr rfl fun i _ => ?_
  simp

/-- The transfer matrix `(Tψ)(x) = Σ_y K(x,y) ψ(y)`. -/
noncomputable def T (w : ZMod N → ℝ) : Hsp N ι →ₗ[ℂ] Hsp N ι where
  toFun ψ := WithLp.toLp 2 (fun x => ∑ y, (kern w x y : ℂ) * ψ y)
  map_add' φ ψ := by
    ext x; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c ψ := by
    ext x; simp [Finset.mul_sum, mul_left_comm]

lemma T_apply (w : ZMod N → ℝ) (ψ : Hsp N ι) (x : ι → ZMod N) :
    T w ψ x = ∑ y, (kern w x y : ℂ) * ψ y := rfl

/-- Product characters `χ_k(x) = ∏_i e(k_i x_i)`. -/
noncomputable def chi (k : ι → ZMod N) : Hsp N ι :=
  WithLp.toLp 2 (fun x => ∏ i, eN (k i * x i))

/-- The vacuum: the constant function `1` (`= χ_0`). -/
noncomputable def Omega : Hsp N ι := WithLp.toLp 2 (fun _ => 1)

lemma chi_zero : chi (0 : ι → ZMod N) = Omega := by
  ext x; simp [chi, Omega]

lemma sum_one_factor {w : ZMod N → ℝ} (hw : IsWeight w) (k x : ZMod N) :
    ∑ t, ((w (x - t) / what w 0 : ℝ) : ℂ) * eN (k * t) = (lam1 w k : ℂ) * eN (k * x) := by
  have e1 : ∑ t, ((w (x - t) / what w 0 : ℝ) : ℂ) * eN (k * t) =
      ∑ n, ((w n / what w 0 : ℝ) : ℂ) * eN (k * (x - n)) :=
    (Fintype.sum_equiv (Equiv.subLeft x) _ _ fun n => by simp).symm
  rw [e1]
  have e2 : ∀ n, ((w n / what w 0 : ℝ) : ℂ) * eN (k * (x - n)) =
      eN (k * x) / (what w 0 : ℂ) * ((w n : ℂ) * eN (-(k * n))) := by
    intro n
    rw [mul_sub, sub_eq_add_neg, eN_add]; push_cast; ring
  simp only [e2]
  rw [← Finset.mul_sum, whatC_eq hw.even, lam1]
  push_cast; ring

/-- **Characters are eigenvectors**: `T χ_k = λ(k) χ_k`, `λ(k) = ∏_i ŵ(k_i)/ŵ(0)`. -/
theorem T_chi {w : ZMod N → ℝ} (hw : IsWeight w) (k : ι → ZMod N) :
    T w (chi k) = (lamG w k : ℂ) • chi k := by
  ext x
  simp only [T_apply, chi, PiLp.smul_apply, smul_eq_mul, kern, lamG]
  push_cast
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i t => ((w (x i - t) : ℂ) / (what w 0 : ℂ)) * eN (k i * t))]
  refine Finset.prod_congr rfl fun i _ => ?_
  have := sum_one_factor hw (k i) (x i)
  push_cast at this
  exact this

lemma T_Omega {w : ZMod N → ℝ} (hw : IsWeight w) : T w (Omega (N := N) (ι := ι)) = Omega := by
  rw [← chi_zero, T_chi hw, lamG_zero hw]; simp

lemma card_G : (Fintype.card (ι → ZMod N) : ℂ) = (N : ℂ) ^ Fintype.card ι := by
  rw [Fintype.card_fun, ZMod.card]; push_cast; rfl

/-- Orthogonality of product characters. -/
lemma inner_chi (k j : ι → ZMod N) :
    ⟪chi k, chi j⟫_ℂ = if k = j then (Fintype.card (ι → ZMod N) : ℂ) else 0 := by
  rw [PiLp.inner_apply]
  simp only [chi, PiLp.toLp_apply, RCLike.inner_apply, map_prod, ← eN_neg,
    ← Finset.prod_mul_distrib, ← eN_add]
  rw [← Fintype.prod_sum (fun i t => eN (j i * t + -(k i * t)))]
  have e : ∀ i, ∑ t, eN (j i * t + -(k i * t)) = if j i - k i = 0 then (N : ℂ) else 0 := by
    intro i; rw [← sum_eN_mul]; congr 1; ext t; ring_nf
  simp only [e]
  rw [Fintype.prod_ite_zero, card_G]
  simp only [Finset.prod_const, Finset.card_univ, sub_eq_zero]
  by_cases h : k = j
  · subst h; simp
  · rw [if_neg h, if_neg]
    intro h'; exact h (funext fun i => (h' i).symm)

/-- Normalised characters. -/
noncomputable def bvec (k : ι → ZMod N) : Hsp N ι :=
  (((Real.sqrt (Fintype.card (ι → ZMod N)))⁻¹ : ℝ) : ℂ) • chi k

lemma orthonormal_bvec : Orthonormal ℂ (bvec (N := N) (ι := ι)) := by
  rw [orthonormal_iff_ite]
  intro k j
  have hc : (0 : ℝ) < Fintype.card (ι → ZMod N) := by exact_mod_cast Fintype.card_pos
  have hs : (Real.sqrt (Fintype.card (ι → ZMod N)))⁻¹ * (Real.sqrt (Fintype.card (ι → ZMod N)))⁻¹
      * (Fintype.card (ι → ZMod N) : ℝ) = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt hc.le, inv_mul_cancel₀ hc.ne']
  simp only [bvec, inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_chi]
  split_ifs
  · rw [← mul_assoc]; exact_mod_cast hs
  · simp

/-- The character orthonormal basis of `ℓ²((ZMod N)^ι)`. -/
noncomputable def charBasis : OrthonormalBasis (ι → ZMod N) ℂ (Hsp N ι) :=
  OrthonormalBasis.mk orthonormal_bvec
    (orthonormal_bvec.linearIndependent.span_eq_top_of_card_eq_finrank'
      (by rw [finrank_euclideanSpace])).ge

lemma charBasis_apply (k : ι → ZMod N) : charBasis (N := N) (ι := ι) k = bvec k := by
  simp [charBasis]

lemma T_charBasis {w : ZMod N → ℝ} (hw : IsWeight w) (k : ι → ZMod N) :
    T w (charBasis k) = (lamG w k : ℂ) • charBasis k := by
  rw [charBasis_apply, bvec, map_smul, T_chi hw, smul_comm]

lemma inner_charBasis_zero (ψ : Hsp N ι) (hψ : ⟪Omega, ψ⟫_ℂ = 0) :
    ⟪charBasis (N := N) (ι := ι) 0, ψ⟫_ℂ = 0 := by
  rw [charBasis_apply, bvec, inner_smul_left, chi_zero, hψ, mul_zero]

/-- `T` is symmetric (the kernel is real and symmetric). -/
theorem T_isSymmetric {w : ZMod N → ℝ} (hw : IsWeight w) : (T (ι := ι) w).IsSymmetric := by
  intro φ ψ
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [T_apply, RCLike.inner_apply, map_sum, map_mul, Complex.conj_ofReal,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [kern_symm hw x y]; ring

/-- `T` commutes with all translations `ψ ↦ ψ(· + g)`; in particular with every residual
(time-independent) gauge transformation, for any boundary condition. -/
theorem T_translate (w : ZMod N → ℝ) (g : ι → ZMod N) (ψ : Hsp N ι) :
    T w (WithLp.toLp 2 (fun x => ψ (x + g))) = WithLp.toLp 2 (fun x => T w ψ (x + g)) := by
  ext x
  simp only [T_apply]
  exact Fintype.sum_equiv (Equiv.addRight g) _ _ fun y => by
    simp [kern_translate]

/-- **Gap bound on `Ω^⊥` (norm).** `‖Tψ‖ ≤ ρ(w) ‖ψ‖` for `ψ ⊥ Ω`, uniformly in `ι`. -/
theorem norm_T_le {w : ZMod N → ℝ} (hw : IsWeight w) {ψ : Hsp N ι}
    (hψ : ⟪Omega, ψ⟫_ℂ = 0) : ‖T w ψ‖ ≤ rho w * ‖ψ‖ := by
  have hsq : ‖T w ψ‖ ^ 2 ≤ (rho w * ‖ψ‖) ^ 2 := by
    rw [← charBasis.sum_sq_norm_inner_right (T w ψ), mul_pow,
      ← charBasis.sum_sq_norm_inner_right ψ, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← T_isSymmetric hw, T_charBasis hw, inner_smul_left, Complex.conj_ofReal, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, mul_pow]
    by_cases hk : k = 0
    · subst hk; rw [inner_charBasis_zero ψ hψ]; simp
    · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_lamG_le hw hk) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _)
    (mul_nonneg (rho_nonneg w) (norm_nonneg _)) two_ne_zero).mp hsq

lemma inner_T_eq {w : ZMod N → ℝ} (hw : IsWeight w) (ψ : Hsp N ι) :
    ⟪ψ, T w ψ⟫_ℂ = ((∑ k, lamG w k * ‖⟪charBasis k, ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) :=
  APEX.YM.inner_diag charBasis (T w) (lamG w) (T_charBasis hw) ψ

/-- **Gap bound on `Ω^⊥` (quadratic form).** `|Re⟪ψ, Tψ⟫| ≤ ρ(w)‖ψ‖²` for `ψ ⊥ Ω`. -/
theorem re_inner_T_le {w : ZMod N → ℝ} (hw : IsWeight w) {ψ : Hsp N ι}
    (hψ : ⟪Omega, ψ⟫_ℂ = 0) : |RCLike.re ⟪ψ, T w ψ⟫_ℂ| ≤ rho w * ‖ψ‖ ^ 2 := by
  rw [inner_T_eq hw]
  simp only [RCLike.re_to_complex, Complex.ofReal_re]
  rw [← charBasis.sum_sq_norm_inner_right ψ, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [abs_mul, abs_of_nonneg (sq_nonneg ‖⟪charBasis k, ψ⟫_ℂ‖)]
  by_cases hk : k = 0
  · subst hk; rw [inner_charBasis_zero ψ hψ]; simp
  · exact mul_le_mul_of_nonneg_right (abs_lamG_le hw hk) (sq_nonneg _)

/-- **Sharpness**: for `N ≥ 2` and at least one link, `ρ(w)` is attained on `Ω^⊥`, so the
norm of `T` restricted to `Ω^⊥` is exactly `ρ(w)` — the single-plaquette value, for every `L`. -/
theorem norm_T_sharp {w : ZMod N → ℝ} (hw : IsWeight w) [Nonempty ι] (hN : 1 < N) :
    ∃ ψ : Hsp N ι, ψ ≠ 0 ∧ ⟪Omega, ψ⟫_ℂ = 0 ∧ ‖T w ψ‖ = rho w * ‖ψ‖ := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  have h10 : (1 : ZMod N) ≠ 0 := by
    have : Fact (1 < N) := ⟨hN⟩
    exact one_ne_zero
  -- a nonzero frequency `k₁ : ZMod N` with `|λ(k₁)| = ρ`
  obtain ⟨k₁, hk₁, hρ⟩ : ∃ k₁ : ZMod N, k₁ ≠ 0 ∧ |lam1 w k₁| = rho w := by
    obtain ⟨k₀, -, hk₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun k : ZMod N => if k = 0 then 0 else |what w k| / what w 0)
    by_cases h0 : k₀ = 0
    · refine ⟨1, h10, le_antisymm (abs_lam1_le_rho hw h10) ?_⟩
      have : rho w = 0 := by rw [rho, hk₀, if_pos h0]
      rw [this]; exact abs_nonneg _
    · refine ⟨k₀, h0, ?_⟩
      rw [rho, hk₀, if_neg h0, lam1, abs_div, abs_of_pos (what_zero_pos hw)]
  let k : ι → ZMod N := Pi.single j k₁
  have hk : k ≠ 0 := by
    intro h; apply hk₁; have := congrFun h j; simpa [k] using this
  have hlam : |lamG w k| = rho w := by
    rw [lamG, Finset.prod_eq_single j]
    · simpa [k] using hρ
    · intro i _ hij; simp [k, hij, lam1_zero hw]
    · simp
  refine ⟨charBasis k, ?_, ?_, ?_⟩
  · intro h; have := charBasis.orthonormal.1 k; rw [h, norm_zero] at this; exact zero_ne_one this
  · rw [charBasis_apply, bvec, inner_smul_right, ← chi_zero, inner_chi, if_neg (Ne.symm hk),
      mul_zero]
  · rw [T_charBasis hw, norm_smul, Complex.norm_real, Real.norm_eq_abs, hlam]

/-- **Holonomy sector (periodic BC).** The characters with constant frequency `k_i ≡ q` are
functions of the total holonomy `Σ_i x_i`, with eigenvalue `λ(q)^L`. -/
theorem chi_const (q : ZMod N) (x : ι → ZMod N) :
    chi (fun _ => q) x = eN (q * ∑ i, x i) := by
  simp only [chi, PiLp.toLp_apply, Finset.mul_sum, eN_sum]

theorem lamG_const (w : ZMod N → ℝ) (q : ZMod N) :
    lamG (ι := ι) w (fun _ => q) = lam1 w q ^ Fintype.card ι := by
  simp [lamG]

/-! ### Connection to `SpectralGap` and `BlockGap` -/

/-- Eigenvalues of `T` on `Ω^⊥` lie in `[−ρ, ρ]`; with `ŵ ≥ 0` they lie in `[0, ρ]`. -/
theorem eigen_perp_bound {w : ZMod N → ℝ} (hw : IsWeight w) (hpd : ∀ k, 0 ≤ what w k)
    (v : Hsp N ι) (l : ℝ) (hv0 : v ≠ 0) (hvΩ : ⟪Omega, v⟫_ℂ = 0)
    (hv : T w v = (l : ℂ) • v) : 0 ≤ l ∧ l ≤ rho w := by
  have hcorr := APEX.YM.transfer_eigen_corr (E := Hsp N ι) (T w) hv 1
  rw [pow_one, pow_one] at hcorr
  have hn : 0 < ‖v‖ ^ 2 := by positivity
  have hlam : ∀ k : ι → ZMod N, 0 ≤ lamG w k := fun k =>
    Finset.prod_nonneg fun i _ => div_nonneg (hpd _) (what_zero_pos hw).le
  constructor
  · have h0 : 0 ≤ RCLike.re ⟪v, T w v⟫_ℂ := by
      rw [inner_T_eq hw]
      simp only [RCLike.re_to_complex, Complex.ofReal_re]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (hlam k) (sq_nonneg _)
    rw [hcorr] at h0
    exact nonneg_of_mul_nonneg_left h0 hn
  · have h1 := (le_abs_self _).trans (re_inner_T_le hw hvΩ)
    rw [hcorr] at h1
    exact le_of_mul_le_mul_right h1 hn

/-- **Transfer bound via `APEX.YM.transfer_bound`.** For a positive, even weight with
nonnegative Fourier transform: `Re⟪ψ, Tⁿψ⟫ ≤ ρⁿ‖ψ‖² ≤ e^{−nΔ}‖ψ‖²` on `Ω^⊥`, uniformly in `ι`. -/
theorem transfer_decay {w : ZMod N → ℝ} (hw : IsWeight w) (hpd : ∀ k, 0 ≤ what w k)
    {ψ : Hsp N ι} (hψ : ⟪Omega, ψ⟫_ℂ = 0) (n : ℕ) :
    RCLike.re ⟪ψ, (T w ^ n) ψ⟫_ℂ ≤ rho w ^ n * ‖ψ‖ ^ 2 ∧
      rho w ^ n * ‖ψ‖ ^ 2 ≤ Real.exp (-(n * gapRate w)) * ‖ψ‖ ^ 2 := by
  refine ⟨APEX.YM.transfer_bound (T_isSymmetric hw) (T_Omega hw)
    (fun v l hv0 hvΩ hv => eigen_perp_bound hw hpd v l hv0 hvΩ hv) hψ n, ?_⟩
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [show -((n : ℝ) * gapRate w) = n * (-gapRate w) by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (rho_nonneg w) (rho_le_exp_neg_gapRate w) n

/-- **Non-vacuous instance of `BlockGap.transfer_of_generator_bound`** (with `a = 1`):
the generator `I − T` satisfies `Re⟪(I−T)ψ,ψ⟫ ≥ (1 − ρ)‖ψ‖²` on `Ω^⊥` with `1 − ρ > 0`. -/
theorem generator_gap {w : ZMod N → ℝ} (hw : IsWeight w) :
    0 < 1 - rho w ∧
      ∀ ψ ∈ {ψ : Hsp N ι | ⟪Omega, ψ⟫_ℂ = 0},
        (1 - rho w) * ‖ψ‖ ^ 2 ≤ RCLike.re ⟪ψ - T w ψ, ψ⟫_ℂ / 1 := by
  refine ⟨sub_pos.mpr (rho_lt_one hw), fun ψ hψ => ?_⟩
  rw [div_one, inner_sub_left, map_sub, inner_self_eq_norm_sq, inner_re_symm]
  have := (le_abs_self _).trans (re_inner_T_le hw hψ)
  nlinarith

theorem transfer_of_generator {w : ZMod N → ℝ} (hw : IsWeight w) {ψ : Hsp N ι}
    (hψ : ⟪Omega, ψ⟫_ℂ = 0) :
    RCLike.re ⟪T w ψ, ψ⟫_ℂ ≤ Real.exp (-(1 * (1 - rho w))) * ‖ψ‖ ^ 2 := by
  have hg := (generator_gap (ι := ι) hw).2
  have h := @APEX.YM.BlockGap.transfer_of_generator_bound ℂ _ (Hsp N ι) _ _ (T w) 1
    (1 - rho w) one_pos {ψ : Hsp N ι | ⟪Omega, ψ⟫_ℂ = 0} hg ψ hψ
  exact h.1.trans h.2

/-- Translation-invariant vectors stay translation-invariant under `T`. In particular every
Gauss-law (gauge-invariant) sector is `T`-invariant, and inherits `norm_T_le`. -/
theorem T_preserves_invariant (w : ZMod N → ℝ) (g : ι → ZMod N) {ψ : Hsp N ι}
    (hψ : ∀ x, ψ (x + g) = ψ x) (x : ι → ZMod N) : T w ψ (x + g) = T w ψ x := by
  have h1 : (WithLp.toLp 2 (fun x => ψ (x + g)) : Hsp N ι) = ψ := by
    ext y; simp [hψ]
  have := congrArg (fun φ : Hsp N ι => φ x) (T_translate w g ψ)
  simp only [h1] at this
  exact this.symm

end Transfer

/-! ## Residual gauge transformations -/

section Gauge

/-- Open chain: `L` links, `L+1` sites; a residual gauge transformation `g` acts on the spatial
link variables by `U_i ↦ U_i + g_i − g_{i+1}`. -/
def gaugeOpen {L : ℕ} (g : Fin (L + 1) → ZMod N) : Fin L → ZMod N :=
  fun i => g i.castSucc - g i.succ

/-- Open BC: residual gauge transformations act transitively on link configurations. -/
theorem gaugeOpen_surjective {L : ℕ} (U : Fin L → ZMod N) :
    ∃ g : Fin (L + 1) → ZMod N, gaugeOpen g = U := by
  classical
  refine ⟨fun s => -∑ j : Fin L, if j.val < s.val then U j else 0, ?_⟩
  funext i
  simp only [gaugeOpen, Fin.coe_castSucc, Fin.val_succ, neg_sub_neg]
  rw [← Finset.sum_sub_distrib]
  have : ∀ j : Fin L, ((if j.val < i.val + 1 then U j else 0) -
      (if j.val < i.val then U j else 0)) = if j = i then U j else 0 := by
    intro j
    by_cases h1 : j = i
    · subst h1; simp
    · have : j.val ≠ i.val := fun h => h1 (Fin.ext h)
      by_cases h2 : j.val < i.val
      · simp [h1, h2, show j.val < i.val + 1 by omega]
      · simp [h1, h2, show ¬ j.val < i.val + 1 by omega]
  simp only [this, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- **Open BC: the gauge-invariant sector is trivial.** A function of the link variables that is
invariant under all residual gauge transformations is constant. Hence with open boundary
conditions the physical (Gauss-law) Hilbert space is one-dimensional (spanned by `Ω`), and the
nontrivial content of the gap statement lives on the full temporal-gauge space (all charge
sectors) or, for periodic BC, on the holonomy sector. -/
theorem openBC_invariant_const {L : ℕ} {α : Type*} (f : (Fin L → ZMod N) → α)
    (hf : ∀ g U, f (U + gaugeOpen g) = f U) (U : Fin L → ZMod N) : f U = f 0 := by
  obtain ⟨g, hg⟩ := gaugeOpen_surjective U
  have := hf g 0
  rwa [zero_add, hg] at this

/-- Periodic chain: `L` links and `L` sites on a circle, `U_i ↦ U_i + g_i − g_{i+1}`. -/
def gaugePer {L : ℕ} (g : ZMod L → ZMod N) : ZMod L → ZMod N := fun i => g i - g (i + 1)

/-- Periodic BC: the holonomy `Σ_i U_i` is gauge invariant. -/
theorem holonomy_gauge_invariant {L : ℕ} [NeZero L] (g : ZMod L → ZMod N)
    (U : ZMod L → ZMod N) : ∑ i, (U + gaugePer g) i = ∑ i, U i := by
  simp only [Pi.add_apply, gaugePer, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have : ∑ i : ZMod L, g (i + 1) = ∑ i, g i :=
    Fintype.sum_equiv (Equiv.addRight 1) _ _ fun i => rfl
  rw [this, sub_self, add_zero]

/-- Periodic BC: the constant-frequency characters (functions of the holonomy) are
gauge invariant; by `lamG_const` their eigenvalues are `λ(q)^L`. -/
theorem chi_const_gauge_invariant {L : ℕ} [NeZero L] (q : ZMod N) (g : ZMod L → ZMod N)
    (U : ZMod L → ZMod N) :
    chi (ι := ZMod L) (fun _ => q) (U + gaugePer g) = chi (ι := ZMod L) (fun _ => q) U := by
  rw [chi_const, chi_const, holonomy_gauge_invariant]

end Gauge

/-! ## The Wilson weight -/

/-- Wilson plaquette weight `w_β(n) = exp(β cos(2π n/N))`. -/
noncomputable def wilson (β : ℝ) (n : ZMod N) : ℝ := Real.exp (β * (eN n).re)

lemma wilson_eq (β : ℝ) (n : ZMod N) :
    wilson β n = Real.exp (β * Real.cos (2 * Real.pi * n.val / N)) := by
  rw [wilson, eN_re]

theorem wilson_isWeight (β : ℝ) : IsWeight (wilson (N := N) β) where
  pos n := Real.exp_pos _
  even n := by simp [wilson, eN_neg, Complex.conj_re]

/-- Fourier coefficients of `cos^m` are nonnegative. -/
lemma cos_pow_fourier_nonneg (m : ℕ) (k : ZMod N) :
    0 ≤ ∑ n, (eN n).re ^ m * (eN (k * n)).re := by
  have hc : ∀ n : ZMod N, (((eN n).re : ℝ) : ℂ) = (eN n + eN (-n)) / 2 := by
    intro n; rw [eN_neg, Complex.add_conj]; push_cast; ring
  let r : ℕ → ℝ := fun j => (m.choose j : ℝ) / 2 ^ m *
    (if ((j : ZMod N) - ((m - j : ℕ) : ZMod N) + k) = 0 then (N : ℝ) else 0)
  have key : ∑ n, (((eN n).re ^ m : ℝ) : ℂ) * eN (k * n) =
      ((∑ j ∈ Finset.range (m + 1), r j : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [Complex.ofReal_pow, hc, div_pow, add_pow, Finset.sum_div, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : ∀ n : ZMod N, eN n ^ j * eN (-n) ^ (m - j) * (m.choose j : ℂ) / 2 ^ m * eN (k * n) =
        (m.choose j : ℂ) / 2 ^ m *
          eN (((j : ZMod N) - ((m - j : ℕ) : ZMod N) + k) * n) := by
      intro n
      rw [← eChar_apply, ← eChar_apply, ← eChar_apply, ← eChar_apply,
        ← AddChar.map_nsmul_eq_pow, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, nsmul_eq_mul]
      rw [show (((j : ZMod N) - ((m - j : ℕ) : ZMod N) + k) * n) =
        (j : ZMod N) * n + ((m - j : ℕ) : ZMod N) * -n + k * n by ring]
      rw [AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
      ring
    simp_rw [this]
    rw [← Finset.mul_sum, sum_eN_mul]
    simp only [r]
    split_ifs <;> push_cast <;> ring
  have hre := congrArg Complex.re key
  rw [Complex.re_sum] at hre
  simp only [Complex.re_ofReal_mul, Complex.ofReal_re] at hre
  rw [hre]
  refine Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) ?_
  split_ifs <;> positivity

/-- **Positivity of the Wilson weight's Fourier transform** (reflection-positivity analogue):
`ŵ_β(k) ≥ 0` for `β ≥ 0`, via `exp(β cos θ) = Σ_m β^m cos^m θ / m!`. -/
theorem wilson_what_nonneg {β : ℝ} (hβ : 0 ≤ β) (k : ZMod N) : 0 ≤ what (wilson β) k := by
  have hs : ∀ n : ZMod N, HasSum (fun m : ℕ => (β * (eN n).re) ^ m / m.factorial * (eN (k * n)).re)
      (wilson β n * (eN (k * n)).re) := by
    intro n
    have := NormedSpace.expSeries_div_hasSum_exp (β * (eN n).re)
    rw [← Real.exp_eq_exp_ℝ] at this
    exact this.mul_right _
  have hsum := hasSum_sum (s := Finset.univ) fun n _ => hs n
  refine HasSum.nonneg (fun m => ?_) hsum
  have e : ∑ n, (β * (eN n).re) ^ m / m.factorial * (eN (k * n)).re =
      β ^ m / m.factorial * ∑ n, (eN n).re ^ m * (eN (k * n)).re := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => ?_; rw [mul_pow]; ring
  rw [e]
  exact mul_nonneg (by positivity) (cos_pow_fourier_nonneg m k)

/-- **Wilson model, all preconditions derived.** For `β ≥ 0`, any `N`, any number of links:
`Re⟪ψ, Tⁿψ⟫ ≤ ρⁿ‖ψ‖² ≤ e^{−nΔ}‖ψ‖²` on `Ω^⊥`, with `ρ = ρ(w_β) < 1` independent of `L`. -/
theorem wilson_transfer_decay {β : ℝ} (hβ : 0 ≤ β) {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ψ : Hsp N ι} (hψ : ⟪Omega, ψ⟫_ℂ = 0) (n : ℕ) :
    RCLike.re ⟪ψ, (T (wilson β) ^ n) ψ⟫_ℂ ≤ rho (wilson (N := N) β) ^ n * ‖ψ‖ ^ 2 ∧
      rho (wilson (N := N) β) ^ n * ‖ψ‖ ^ 2 ≤
        Real.exp (-(n * gapRate (wilson (N := N) β))) * ‖ψ‖ ^ 2 ∧
      rho (wilson (N := N) β) < 1 :=
  ⟨(transfer_decay (wilson_isWeight β) (wilson_what_nonneg hβ) hψ n).1,
   (transfer_decay (wilson_isWeight β) (wilson_what_nonneg hβ) hψ n).2,
   rho_lt_one (wilson_isWeight β)⟩

end APEX.YM.ZNGauge2D

