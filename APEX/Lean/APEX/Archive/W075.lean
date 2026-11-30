import APEX.Spectral.Prony
import APEX.Archive.W076
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# FBS3R-W075 (2026-08-10), *Finite Dilation Algebra of Round Euclidean B⁴/S³ Valuation Profiles:
Exact Invariants, Homogeneous Gravity Closure, and Executed Null Tests*, Section VI

Audit claim `FBS3R-W075#2` (statement: "complete invariants, Fisher-length rigidity, and the
Koopman–Hankel spectral fingerprint for finite dilation profiles, Thms VI.1–VI.9").
The profile is written in the logarithmic scale `x = ln(A/A_*)`, so `D = A d/dA = d/dx`:
`ε(x) = E c s 0 x = Σ_i c_i e^{s_i x}`, `Dⁿε = E c s n` (`iteratedDeriv_E`). The branch fractions
are `π_i = frac`, the normalized jet is `𝔪_n = mom`, and the cumulants are `κ_n = kap n = Dⁿ ln ε`.

## Proved (no sorry, standard axioms only)
* **Thm VI.1 (Hankel-pencil fingerprint)**, `hankel_pencil_profile`: for nonzero amplitudes and
  distinct weights, at every `x`, `det H₀ ≠ 0`, `det(λH₀−H₁)/det H₀ = ∏(λ−s_j)`, and the
  generalized eigenvalues of `(H₁,H₀)` are exactly the `s_j`. Also `det_H0` / `det_H0_exp`
  (`det H₀ = Δ(s)² ∏C_j e^{s_j x}`), `hasDerivAt_log_det_H0` (`D ln|det H₀| = Σ s_j`),
  `trace_K_pow` (`tr (H₀⁻¹H₁)ⁿ = Σ s_jⁿ`), `vandermonde_sq_values` (82944, 144, 9),
  `power_sum_values` ((−5,15,−35,99), (−6,14,−36,98)). Generic field versions: `det_pencil`,
  `det_pencil_div`, `pencil_eigen_iff`, `pencil_matrix_similar`, `trace_pencil_pow`.
* **Lean target** `hankel_pencil_fingerprint`: positive weights `w`, distinct `s`, moments
  `Σ w_i (e^{s_i})ⁿ`: the pencil's generalized eigenvalues are exactly the `e^{s_i}`.
* **Thm VI.2 (jet simplex)**, `jet_simplex`, `jet_cone`, `bary_spec`, `bary_unique`: the five
  explicit Lagrange formulas recover the branch fractions from `(𝔪₁,…,𝔪₄)`; nonnegative branch
  energy ⇔ the five expressions are `≥ 0` ⇔ the jet lies in the convex hull of `(s,s²,s³,s⁴)`,
  `s ∈ S_val` (written as an explicit convex combination).
* **Thm VI.3 (cumulants)**: `kap_eq_cumulant` (`κ_n` is the `n`-th cumulant of `π(x)`, via the
  Leibniz moment identity `E_succ`), `hasDerivAt_kap` (`Dκ_n = κ_{n+1}`), `kap_one`, `kap_two`,
  `hasDerivAt_frac` (replicator `Dπ_s = (s−κ₁)π_s`), `mom_eq_bell` (`Dⁿε/ε = B_n(κ)`), and the
  amplitude-free closures as equivalences for positive finite mixtures:
  `valuation_bell_closure` (`B₅+5B₄+5B₃−5B₂−6B₁ ≡ 0` ⇔ support ⊆ `{1,0,−1,−2,−3}`),
  `boundary_bell_closure`, `endpoint_bell_closure`; `fisher_info_eq` (`I_x = κ₂`), `eos_flow`.
* **Thm VI.4 (Hankel inertia)**, `hankel_inertia`, `hankel_pos_index`, `hankel_posDef_iff`:
  `H₀` is nondegenerate; the maximal dimension of a positive (negative) definite subspace of its
  quadratic form is `#{C_j>0}` (`#{C_j<0}`); `H₀ ≻ 0` ⇔ all `C_j > 0`.
* **Thm VI.5**, `crossratio_complete`, `Q_branch_const`: on consecutive support the `k−2`
  adjacent cross-ratios `Q_n` are scale invariant and are a complete orbit invariant.
* **Thm VI.6** (with `APEX.Archive.W076.thm_VI_6`: free action, orbit space `≅ ℝ^k/span{1,s}`,
  dimension `k−2`): `mono_complete`, `basis_mono_complete` (the monomials `∏c_i^{a_i}` over a
  basis of `ker B` separate orbits), `invariant_factors` (every orbit-invariant function factors
  through them), `finrank_kerB` (`dim ker B = k−2`), `mem_V_iff_orth`, `triple_mem_kerB`.
* **Thm VI.7**, `replicator_integral` (`∏ π_i(x)^{a_i}` constant for `a ∈ ker B`), `log_odds`.
* **Thm VI.8 (discrete Koopman–Hankel)**, `discrete_koopman_hankel`: for every window start `n`,
  `det(λY₀−Y₁)/det Y₀ = ∏(λ−r_j)`, eigenvalues exactly `r_j = e^{s_j h}`, `s_j = ln r_j/h`,
  `det Y₀⁽ⁿ⁺¹⁾/det Y₀⁽ⁿ⁾ = ∏ r_j = e^{hΣs_j}`.
* **Thm VI.9 (Fisher/cumulant sum rules)**, `fisher_sum_rules`: every `κ_n`, `n ≥ 2`, is
  Lebesgue integrable on `ℝ`; `∫ κ₂ = s₊ − s₋`; `∫ κ_n = 0` for `n ≥ 3`. Supporting:
  `abs_kap_le` (uniform exponential tail bound `|κ_n| ≤ Cb_n (1 − π_t)`), `tendsto_kap1_atTop/Bot`,
  `tendsto_kap_atTop/Bot`, `integrable_kap`.
* **Thm VI.12 (Fisher-length rigidity)**, `fisher_length_rigidity`: `L_F = ∫√κ₂ ≥ π`, with
  equality iff every active weight is an endpoint, and `L_F − π = ∫(√κ₂ − κ₂/√((M−κ₁)(κ₁−m)))dx`;
  `bd_slack` (exact Bhatia–Davis slack `Σ π_i (M−s_i)(s_i−m)`). The equality case gives
  Cor. VI.11.1 (`L_F = π` for two branches).

## Not formalised
* The observable `(w, Dw, D²w, D³w)` rewritings (Cors. after VI.2/VI.3) and Thm VI.10, VI.13.
* VI.12's excess formula is given in the variable `x`; the paper's `μ = κ₁` form is the same
  integral after the substitution `dμ = κ₂ dx`, which is not carried out here.
* "Smooth" in VI.6: the factorization `invariant_factors` is set-theoretic.
* The equivalence in VI.3 is proved within finite exponential mixtures (the class of the paper);
  the ODE characterization (Thm IV.1) for general `C⁵` profiles is not formalised.
-/

open Finset Matrix
open scoped ContDiff

namespace APEX.Archive.W075

open APEX.Spectral

section Pencil
variable {K : Type*} [Field K] {p : ℕ}

/-- `H₁ = Vᵀ diag(w x) V` (shifted Hankel matrix of moments). -/
theorem hankel_shift_eq (w x : Fin p → K) :
    hankel (fun n => pmoment w x (n + 1)) p
      = (vand x)ᵀ * Matrix.diagonal (fun i => w i * x i) * vand x := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [hankel, pmoment, vand, Matrix.of_apply, Matrix.mul_diagonal,
    Matrix.transpose_apply, pow_add, pow_one]
  refine sum_congr rfl fun k _ => ?_
  ring

theorem pencil_eq (w x : Fin p → K) (l : K) :
    l • hankel (pmoment w x) p - hankel (fun n => pmoment w x (n + 1)) p
      = (vand x)ᵀ * Matrix.diagonal (fun i => w i * (l - x i)) * vand x := by
  rw [hankel_eq_vand, hankel_shift_eq]
  have : Matrix.diagonal (fun i => w i * (l - x i))
      = l • Matrix.diagonal w - Matrix.diagonal (fun i => w i * x i) := by
    ext i j
    by_cases h : i = j
    · subst h; simp; ring
    · simp [Matrix.diagonal_apply_ne _ h]
  rw [this, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- **Pencil determinant**: `det(λH₀ − H₁) = det H₀ · ∏ (λ − x_i)`. -/
theorem det_pencil (w x : Fin p → K) (l : K) :
    (l • hankel (pmoment w x) p - hankel (fun n => pmoment w x (n + 1)) p).det
      = (hankel (pmoment w x) p).det * ∏ i, (l - x i) := by
  rw [pencil_eq, hankel_eq_vand]
  simp only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal, prod_mul_distrib]
  ring

/-- The normalized characteristic polynomial of the pencil is the Prony polynomial. -/
theorem det_pencil_div {w x : Fin p → K} (hx : Function.Injective x) (hw : ∀ i, w i ≠ 0) (l : K) :
    (l • hankel (pmoment w x) p - hankel (fun n => pmoment w x (n + 1)) p).det
      / (hankel (pmoment w x) p).det = ∏ i, (l - x i) := by
  rw [det_pencil, mul_div_cancel_left₀ _ (det_hankel_ne_zero hx hw)]

/-- **Generalized eigenvalues of the Hankel pencil `(H₁, H₀)` are exactly the nodes.** -/
theorem pencil_eigen_iff {w x : Fin p → K} (hx : Function.Injective x) (hw : ∀ i, w i ≠ 0) (l : K) :
    (∃ v : Fin p → K, v ≠ 0 ∧
        hankel (fun n => pmoment w x (n + 1)) p *ᵥ v = l • (hankel (pmoment w x) p *ᵥ v))
      ↔ ∃ i, x i = l := by
  have key : (∃ v : Fin p → K, v ≠ 0 ∧
        hankel (fun n => pmoment w x (n + 1)) p *ᵥ v = l • (hankel (pmoment w x) p *ᵥ v)) ↔
      (l • hankel (pmoment w x) p - hankel (fun n => pmoment w x (n + 1)) p).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine exists_congr fun v => and_congr_right fun _ => ?_
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, sub_eq_zero, eq_comm]
  rw [key, det_pencil, mul_eq_zero, or_iff_right (det_hankel_ne_zero hx hw),
    prod_eq_zero_iff]
  simp [sub_eq_zero, eq_comm]

/-- `K = H₀⁻¹ H₁ = V⁻¹ diag(x) V` (similar to `diag(x)`), hence `tr Kⁿ = Σ x_iⁿ`. -/
theorem pencil_matrix_similar {w x : Fin p → K} (hx : Function.Injective x) (hw : ∀ i, w i ≠ 0) :
    (hankel (pmoment w x) p)⁻¹ * hankel (fun n => pmoment w x (n + 1)) p
      = (vand x)⁻¹ * Matrix.diagonal x * vand x := by
  have hV : IsUnit (vand x).det := isUnit_iff_ne_zero.mpr (det_vand_ne_zero hx)
  have hVt : IsUnit ((vand x)ᵀ).det := by rw [Matrix.det_transpose]; exact hV
  have hD : IsUnit (Matrix.diagonal w).det := by
    rw [Matrix.det_diagonal]; exact isUnit_iff_ne_zero.mpr (prod_ne_zero_iff.mpr fun i _ => hw i)
  rw [hankel_eq_vand, hankel_shift_eq, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  have : Matrix.diagonal (fun i => w i * x i) = Matrix.diagonal w * Matrix.diagonal x := by
    rw [Matrix.diagonal_mul_diagonal]
  rw [this]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((vand x)ᵀ)⁻¹, Matrix.nonsing_inv_mul _ hVt, Matrix.one_mul,
    ← Matrix.mul_assoc (Matrix.diagonal w)⁻¹, Matrix.nonsing_inv_mul _ hD, Matrix.one_mul]

theorem trace_pencil_pow {w x : Fin p → K} (hx : Function.Injective x) (hw : ∀ i, w i ≠ 0)
    (n : ℕ) :
    (((hankel (pmoment w x) p)⁻¹ * hankel (fun n => pmoment w x (n + 1)) p) ^ n).trace
      = ∑ i, x i ^ n := by
  have hV : IsUnit (vand x).det := isUnit_iff_ne_zero.mpr (det_vand_ne_zero hx)
  rw [pencil_matrix_similar hx hw]
  have hpow : ∀ n : ℕ, ((vand x)⁻¹ * Matrix.diagonal x * vand x) ^ n
      = (vand x)⁻¹ * Matrix.diagonal x ^ n * vand x := by
    intro n
    induction n with
    | zero => simp [Matrix.nonsing_inv_mul _ hV]
    | succ n ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (vand x) (vand x)⁻¹, Matrix.mul_nonsing_inv _ hV, Matrix.one_mul]
  rw [hpow, Matrix.trace_mul_cycle, Matrix.mul_nonsing_inv _ hV, Matrix.one_mul,
    Matrix.diagonal_pow, Matrix.trace_diagonal]
  rfl

end Pencil

section Mixture
variable {k : ℕ} (c s : Fin k → ℝ)

/-- `E n x = Σ_i c_i s_iⁿ e^{s_i x}`; `E 0` is the profile `ε` in `x = ln(A/A_*)`, and
`E n = Dⁿ ε` (`iteratedDeriv_E`). -/
noncomputable def E (n : ℕ) (x : ℝ) : ℝ := ∑ i, c i * s i ^ n * Real.exp (s i * x)

theorem hasDerivAt_E (n : ℕ) (x : ℝ) : HasDerivAt (E c s n) (E c s (n + 1) x) x := by
  unfold E
  have h : ∀ i ∈ (univ : Finset (Fin k)), HasDerivAt (fun x => c i * s i ^ n * Real.exp (s i * x))
      (c i * s i ^ (n + 1) * Real.exp (s i * x)) x := by
    intro i _
    have h := (((hasDerivAt_id' x).const_mul (s i)).exp).const_mul (c i * s i ^ n)
    convert h using 1
    ring
  exact HasDerivAt.fun_sum h

theorem deriv_E (n : ℕ) : deriv (E c s n) = E c s (n + 1) :=
  funext fun x => (hasDerivAt_E c s n x).deriv

theorem iteratedDeriv_E (n : ℕ) : iteratedDeriv n (E c s 0) = E c s n := by
  induction n with
  | zero => simp
  | succ n ih => rw [iteratedDeriv_succ, ih, deriv_E]

theorem contDiff_E (n : ℕ) : ContDiff ℝ ∞ (E c s n) := by
  unfold E
  refine ContDiff.sum fun i _ => ?_
  exact contDiff_const.mul ((contDiff_const.mul contDiff_id).exp)

/-- The derivative jet of the profile is the moment sequence of the weights `c_i e^{s_i x}`. -/
theorem E_eq_pmoment (n : ℕ) (x : ℝ) :
    E c s n x = pmoment (fun i => c i * Real.exp (s i * x)) s n := by
  simp only [E, pmoment]
  refine sum_congr rfl fun i _ => by ring

/-- Linear independence of exponentials with distinct rates. -/
theorem exp_indep {b : Fin k → ℝ} (hs : Function.Injective s)
    (h : ∀ x, ∑ i, b i * Real.exp (s i * x) = 0) : ∀ i, b i = 0 := by
  have h0 : E b s 0 = fun _ => 0 := by
    funext x; simpa [E] using h x
  have hn : ∀ n, E b s n 0 = 0 := by
    intro n
    rw [← iteratedDeriv_E, h0]
    simp
  have hv : (vand s)ᵀ *ᵥ b = 0 := by
    funext n
    have := hn n
    simp only [E, mul_zero, Real.exp_zero, mul_one] at this
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, vand, Matrix.of_apply,
      Pi.zero_apply]
    rw [← this]
    exact sum_congr rfl fun i _ => mul_comm _ _
  have hdet : ((vand s)ᵀ).det ≠ 0 := by rw [Matrix.det_transpose]; exact det_vand_ne_zero hs
  intro i
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet hv) i

variable {c s}

theorem E0_pos (hk : 0 < k) (hc : ∀ i, 0 < c i) (x : ℝ) : 0 < E c s 0 x := by
  unfold E
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  exact sum_pos (fun i _ => by simp only [pow_zero, mul_one]; exact mul_pos (hc i) (Real.exp_pos _))
    univ_nonempty

variable (c s)

/-- `L = ln ε` and the cumulant functions `κ_n = Dⁿ ln ε`. -/
noncomputable def L (x : ℝ) : ℝ := Real.log (E c s 0 x)
noncomputable def kap (n : ℕ) : ℝ → ℝ := iteratedDeriv n (L c s)

/-- Branch fractions `π_i = c_i e^{s_i x}/ε`. -/
noncomputable def frac (i : Fin k) (x : ℝ) : ℝ := c i * Real.exp (s i * x) / E c s 0 x

/-- Normalized derivative moments `𝔪_n = Dⁿε/ε`. -/
noncomputable def mom (x : ℝ) (n : ℕ) : ℝ := E c s n x / E c s 0 x

variable {c s}

theorem mom_eq (x : ℝ) (n : ℕ) :
    mom c s x n = ∑ i, s i ^ n * frac c s i x := by
  simp only [mom, frac, E, sum_div]
  refine sum_congr rfl fun i _ => by ring

theorem frac_pos (hk : 0 < k) (hc : ∀ i, 0 < c i) (i : Fin k) (x : ℝ) : 0 < frac c s i x :=
  div_pos (mul_pos (hc i) (Real.exp_pos _)) (E0_pos hk hc x)

theorem sum_frac (hk : 0 < k) (hc : ∀ i, 0 < c i) (x : ℝ) : ∑ i, frac c s i x = 1 := by
  have := mom_eq (c := c) (s := s) x 0
  simp only [pow_zero, one_mul] at this
  rw [← this, mom, div_self (E0_pos hk hc x).ne']

theorem contDiff_L (hk : 0 < k) (hc : ∀ i, 0 < c i) : ContDiff ℝ ∞ (L c s) :=
  (contDiff_E c s 0).log fun x => (E0_pos hk hc x).ne'

theorem hasDerivAt_L (hk : 0 < k) (hc : ∀ i, 0 < c i) (x : ℝ) :
    HasDerivAt (L c s) (E c s 1 x / E c s 0 x) x :=
  (hasDerivAt_E c s 0 x).log (E0_pos hk hc x).ne'

theorem hasDerivAt_kap (hk : 0 < k) (hc : ∀ i, 0 < c i) (n : ℕ) (x : ℝ) :
    HasDerivAt (kap c s n) (kap c s (n + 1) x) x := by
  have hd := (contDiff_L (s := s) hk hc).differentiable_iteratedDeriv n
    (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n))
  unfold kap
  rw [iteratedDeriv_succ]
  exact (hd x).hasDerivAt

theorem kap_one (hk : 0 < k) (hc : ∀ i, 0 < c i) (x : ℝ) : kap c s 1 x = mom c s x 1 := by
  simp only [kap, iteratedDeriv_one, mom]
  exact (hasDerivAt_L hk hc x).deriv

/-- **Moment–cumulant (Leibniz) identity**: `D^{n+1}ε = Σ_{j≤n} C(n,j) κ_{j+1} D^{n-j}ε`. -/
theorem E_succ (hk : 0 < k) (hc : ∀ i, 0 < c i) (n : ℕ) (x : ℝ) :
    E c s (n + 1) x = ∑ j ∈ range (n + 1), (n.choose j : ℝ) * kap c s (j + 1) x * E c s (n - j) x := by
  have hfun : deriv (E c s 0) = (deriv (L c s)) * E c s 0 := by
    funext y
    rw [deriv_E, Pi.mul_apply, (hasDerivAt_L hk hc y).deriv, div_mul_cancel₀ _ (E0_pos hk hc y).ne']
  have hL' : ContDiff ℝ ∞ (deriv (L c s)) := (contDiff_infty_iff_deriv.mp (contDiff_L hk hc)).2
  have hle : (n : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  calc E c s (n + 1) x = iteratedDeriv (n + 1) (E c s 0) x := by rw [iteratedDeriv_E]
    _ = iteratedDeriv n (deriv (L c s) * E c s 0) x := by rw [iteratedDeriv_succ', hfun]
    _ = ∑ i ∈ range (n + 1), (n.choose i : ℝ) * iteratedDeriv i (deriv (L c s)) x
          * iteratedDeriv (n - i) (E c s 0) x :=
        iteratedDeriv_mul (hL'.contDiffAt.of_le hle) ((contDiff_E c s 0).contDiffAt.of_le hle)
    _ = _ := by
        refine sum_congr rfl fun i _ => ?_
        rw [iteratedDeriv_E, kap, iteratedDeriv_succ']

/-- **`κ_n` is the `n`-th cumulant of the branch distribution `π(x)`** (`n ≥ 1`), where
`𝔪_a(x) = Σ_i s_iᵃ π_i(x)` are its moments and `cumulant` is the moment→cumulant recursion. -/
theorem kap_eq_cumulant (hk : 0 < k) (hc : ∀ i, 0 < c i) (x : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    kap c s n x = cumulant (mom c s x) n := by
  have hm0 : mom c s x 0 = 1 := div_self (E0_pos hk hc x).ne'
  have h := cumulant_unique (mom c s x) (fun n => if n = 0 then 0 else kap c s n x) hm0
    (by simp) (fun n => by
      simp only [mom]
      rw [E_succ hk hc, sum_div]
      refine sum_congr rfl fun j _ => ?_
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
      ring)
  have := congrFun h n
  simp only [show n ≠ 0 by omega, ite_false] at this
  exact this

/-- `κ₂` is the variance of `π(x)`. -/
theorem kap_two (hk : 0 < k) (hc : ∀ i, 0 < c i) (x : ℝ) :
    kap c s 2 x = mom c s x 2 - mom c s x 1 ^ 2 := by
  have h1 : cumulant (mom c s x) 1 = mom c s x 1 := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, cumulant_succ]; simp
  rw [kap_eq_cumulant hk hc x (by norm_num), show (2 : ℕ) = 1 + 1 from rfl, cumulant_succ,
    sum_range_one]
  norm_num [h1]
  ring

/-- **Replicator equation** `Dπ_i = (s_i − κ₁) π_i`. -/
theorem hasDerivAt_frac (hk : 0 < k) (hc : ∀ i, 0 < c i) (i : Fin k) (x : ℝ) :
    HasDerivAt (frac c s i) ((s i - kap c s 1 x) * frac c s i x) x := by
  have h1 : HasDerivAt (fun x => c i * Real.exp (s i * x)) (c i * (Real.exp (s i * x) * s i)) x := by
    have := (((hasDerivAt_id x).const_mul (s i)).exp).const_mul (c i)
    simpa using this
  have h := h1.div (hasDerivAt_E c s 0 x) (E0_pos hk hc x).ne'
  have e : frac c s i = fun y => c i * Real.exp (s i * y) / E c s 0 y := rfl
  rw [e]
  convert h using 1
  rw [kap_one hk hc, mom]
  have := (E0_pos (s := s) hk hc x).ne'
  simp only [zero_add]
  field_simp

end Mixture

section Bell
variable {k : ℕ} {c s : Fin k → ℝ}

/-- Complete exponential Bell polynomials as the recursion `B₀ = 1`,
`B_{n+1} = Σ_{j≤n} C(n,j) κ_{j+1} B_{n-j}` (moments from cumulants). -/
def bell (κ : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => ∑ j : Fin (n + 1), (n.choose j : ℝ) * κ (j + 1) * bell κ (n - j)
decreasing_by omega

theorem bell_succ (κ : ℕ → ℝ) (n : ℕ) :
    bell κ (n + 1) = ∑ j ∈ range (n + 1), (n.choose j : ℝ) * κ (j + 1) * bell κ (n - j) := by
  rw [bell, Fin.sum_univ_eq_sum_range (fun j => (n.choose j : ℝ) * κ (j + 1) * bell κ (n - j))]

/-- `Dⁿε / ε = Bₙ(κ₁, …, κₙ)`. -/
theorem mom_eq_bell (hk : 0 < k) (hc : ∀ i, 0 < c i) (x : ℝ) (n : ℕ) :
    mom c s x n = bell (fun j => kap c s j x) n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simp [mom, bell, div_self (E0_pos (s := s) hk hc x).ne']
    · rw [bell_succ, mom, E_succ hk hc, sum_div]
      refine sum_congr rfl fun j hj => ?_
      rw [← ih (n - j) (by omega), mom]
      ring

theorem E_eq_bell (hk : 0 < k) (hc : ∀ i, 0 < c i) (x : ℝ) (n : ℕ) :
    E c s n x = E c s 0 x * bell (fun j => kap c s j x) n := by
  rw [← mom_eq_bell hk hc, mom, mul_div_cancel₀ _ (E0_pos (s := s) hk hc x).ne']

/-- Abstract closure lemma: a quantity `B x` with `B x · ε x = Σ_i c_i q(s_i) e^{s_i x}` vanishes
identically iff `q` vanishes on the whole active support. -/
theorem closure_aux (hk : 0 < k) (hc : ∀ i, 0 < c i) (hs : Function.Injective s) (q : ℝ → ℝ)
    (B : ℝ → ℝ) (hB : ∀ x, B x * E c s 0 x = ∑ i, c i * q (s i) * Real.exp (s i * x)) :
    (∀ x, B x = 0) ↔ ∀ i, q (s i) = 0 := by
  constructor
  · intro h i
    have := exp_indep s (b := fun i => c i * q (s i)) hs (fun x => by rw [← hB, h, zero_mul])
    exact (mul_eq_zero.mp (this i)).resolve_left (hc i).ne'
  · intro h x
    have := hB x
    simp only [h, mul_zero, zero_mul, sum_const_zero] at this
    exact (mul_eq_zero.mp this).resolve_right (E0_pos hk hc x).ne'

/-- **Thm VI.3 (full valuation closure, amplitude-free).** For a positive finite exponential
mixture with distinct rates, the Bell identity `B₅+5B₄+5B₃−5B₂−6B₁ = 0` (in the cumulants
`κ_n(x) = Dⁿ ln ε`) holds for all `x` iff the active support lies in `S_val = {1,0,−1,−2,−3}`,
i.e. iff `P_val(D)ε = 0`. -/
theorem valuation_bell_closure (hk : 0 < k) (hc : ∀ i, 0 < c i) (hs : Function.Injective s) :
    (∀ x, let B := bell (fun j => kap c s j x)
      B 5 + 5 * B 4 + 5 * B 3 - 5 * B 2 - 6 * B 1 = 0) ↔
    ∀ i, s i = 1 ∨ s i = 0 ∨ s i = -1 ∨ s i = -2 ∨ s i = -3 := by
  have h := closure_aux hk hc hs (fun z => z ^ 5 + 5 * z ^ 4 + 5 * z ^ 3 - 5 * z ^ 2 - 6 * z)
    (fun x => let B := bell (fun j => kap c s j x)
      B 5 + 5 * B 4 + 5 * B 3 - 5 * B 2 - 6 * B 1) (fun x => by
        simp only
        have e : ∀ n, bell (fun j => kap c s j x) n * E c s 0 x = E c s n x := fun n => by
          rw [E_eq_bell hk hc x n]; ring
        rw [show ∀ a b c d f g : ℝ, (a + 5 * b + 5 * c - 5 * d - 6 * f) * g
          = a * g + 5 * (b * g) + 5 * (c * g) - 5 * (d * g) - 6 * (f * g) from fun _ _ _ _ _ _ => by
            ring, e, e, e, e, e]
        simp only [E, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
        refine sum_congr rfl fun i _ => by ring)
  rw [h]
  refine forall_congr' fun i => ?_
  have hf : (s i) ^ 5 + 5 * s i ^ 4 + 5 * s i ^ 3 - 5 * s i ^ 2 - 6 * s i
      = (s i - 1) * s i * (s i + 1) * (s i + 2) * (s i + 3) := by ring
  simp only [hf, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]
  tauto

/-- Boundary face: `B₄+6B₃+11B₂+6B₁ = 0` iff the support lies in `{0,−1,−2,−3}`. -/
theorem boundary_bell_closure (hk : 0 < k) (hc : ∀ i, 0 < c i) (hs : Function.Injective s) :
    (∀ x, let B := bell (fun j => kap c s j x)
      B 4 + 6 * B 3 + 11 * B 2 + 6 * B 1 = 0) ↔
    ∀ i, s i = 0 ∨ s i = -1 ∨ s i = -2 ∨ s i = -3 := by
  have h := closure_aux hk hc hs (fun z => z ^ 4 + 6 * z ^ 3 + 11 * z ^ 2 + 6 * z)
    (fun x => let B := bell (fun j => kap c s j x)
      B 4 + 6 * B 3 + 11 * B 2 + 6 * B 1) (fun x => by
        simp only
        have e : ∀ n, bell (fun j => kap c s j x) n * E c s 0 x = E c s n x := fun n => by
          rw [E_eq_bell hk hc x n]; ring
        rw [show ∀ a b c d g : ℝ, (a + 6 * b + 11 * c + 6 * d) * g
          = a * g + 6 * (b * g) + 11 * (c * g) + 6 * (d * g) from fun _ _ _ _ _ => by
            ring, e, e, e, e]
        simp only [E, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun i _ => by ring)
  rw [h]
  refine forall_congr' fun i => ?_
  have hf : (s i) ^ 4 + 6 * s i ^ 3 + 11 * s i ^ 2 + 6 * s i
      = s i * (s i + 1) * (s i + 2) * (s i + 3) := by ring
  simp only [hf, mul_eq_zero, add_eq_zero_iff_eq_neg]
  tauto

/-- Endpoint class: `B₂+3B₁ = 0` iff the support lies in `{0,−3}`. -/
theorem endpoint_bell_closure (hk : 0 < k) (hc : ∀ i, 0 < c i) (hs : Function.Injective s) :
    (∀ x, let B := bell (fun j => kap c s j x)
      B 2 + 3 * B 1 = 0) ↔ ∀ i, s i = 0 ∨ s i = -3 := by
  have h := closure_aux hk hc hs (fun z => z ^ 2 + 3 * z)
    (fun x => let B := bell (fun j => kap c s j x)
      B 2 + 3 * B 1) (fun x => by
        simp only
        have e : ∀ n, bell (fun j => kap c s j x) n * E c s 0 x = E c s n x := fun n => by
          rw [E_eq_bell hk hc x n]; ring
        rw [show ∀ a b g : ℝ, (a + 3 * b) * g = a * g + 3 * (b * g) from fun _ _ _ => by
            ring, e, e]
        simp only [E, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun i _ => by ring)
  rw [h]
  refine forall_congr' fun i => ?_
  have hf : (s i) ^ 2 + 3 * s i = s i * (s i + 3) := by ring
  simp only [hf, mul_eq_zero, add_eq_zero_iff_eq_neg]

/-- **Fisher information** `I_x = Σ π_i (D ln π_i)² = κ₂`, with `D ln π_i = s_i − κ₁`. -/
theorem fisher_info_eq (hk : 0 < k) (hc : ∀ i, 0 < c i) (x : ℝ) :
    (∀ i, HasDerivAt (fun y => Real.log (frac c s i y)) (s i - kap c s 1 x) x) ∧
    ∑ i, frac c s i x * (s i - kap c s 1 x) ^ 2 = kap c s 2 x := by
  refine ⟨fun i => ?_, ?_⟩
  · have h := (hasDerivAt_frac (s := s) hk hc i x).log (frac_pos (s := s) hk hc i x).ne'
    convert h using 1
    field_simp [(frac_pos (s := s) hk hc i x).ne']
  · rw [kap_two hk hc, kap_one hk hc, mom_eq, mom_eq]
    have h1 := sum_frac (s := s) hk hc x
    simp only [pow_one]
    have : ∀ i, frac c s i x * (s i - ∑ j, s j * frac c s j x) ^ 2
        = s i ^ 2 * frac c s i x - 2 * (∑ j, s j * frac c s j x) * (s i * frac c s i x)
          + (∑ j, s j * frac c s j x) ^ 2 * frac c s i x := fun i => by ring
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, h1]
    ring

/-- Log-convexity and monotone equation of state: `D²ln ε = κ₂ = Var_π(s) ≥ 0` and, for
`w = −1 − κ₁/3`, `Dw = −κ₂/3 ≤ 0`. -/
theorem eos_flow (hk : 0 < k) (hc : ∀ i, 0 < c i) (x : ℝ) :
    HasDerivAt (fun y => -1 - kap c s 1 y / 3) (-(kap c s 2 x) / 3) x ∧ 0 ≤ kap c s 2 x := by
  refine ⟨?_, ?_⟩
  · have h := ((hasDerivAt_kap (s := s) hk hc 1 x).div_const 3).const_sub (-1)
    convert h using 1; ring
  · rw [← (fisher_info_eq hk hc x).2]
    exact sum_nonneg fun i _ => mul_nonneg (frac_pos hk hc i x).le (sq_nonneg _)

end Bell

section JetSimplex

/-- The valuation support `S_val = (1, 0, −1, −2, −3)`. -/
def sval : Fin 5 → ℝ := ![1, 0, -1, -2, -3]

/-- The five barycentric (Lagrange) coordinates of a normalized jet `(𝔪₁,…,𝔪₄)`. -/
noncomputable def bary (m : ℕ → ℝ) : Fin 5 → ℝ :=
  ![(m 4 + 6 * m 3 + 11 * m 2 + 6 * m 1) / 24,
    1 + (5 * m 1 - 5 * m 2 - 5 * m 3 - m 4) / 6,
    (m 4 + 4 * m 3 + m 2 - 6 * m 1) / 4,
    (-m 4 - 3 * m 3 + m 2 + 3 * m 1) / 6,
    (m 4 + 2 * m 3 - m 2 - 2 * m 1) / 24]

/-- The barycentric coordinates reproduce the jet: `Σ bary = 1`, `Σ bary_i s_iⁿ = 𝔪ₙ` (n=1..4). -/
theorem bary_spec (m : ℕ → ℝ) :
    ∑ i, bary m i = 1 ∧ ∀ n ∈ ({1, 2, 3, 4} : Finset ℕ), ∑ i, bary m i * sval i ^ n = m n := by
  refine ⟨?_, ?_⟩
  · simp [Fin.sum_univ_five, bary]; ring
  · intro n hn
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl <;>
      · simp [Fin.sum_univ_five, bary, sval]; ring

/-- Uniqueness: any weights `λ` on `S_val` with `Σ λ = 1` and moments `𝔪₁..𝔪₄` equal `bary 𝔪`. -/
theorem bary_unique (m : ℕ → ℝ) (l : Fin 5 → ℝ) (h0 : ∑ i, l i = 1)
    (hm : ∀ n ∈ ({1, 2, 3, 4} : Finset ℕ), ∑ i, l i * sval i ^ n = m n) : l = bary m := by
  have h1 := hm 1 (by simp); have h2 := hm 2 (by simp)
  have h3 := hm 3 (by simp); have h4 := hm 4 (by simp)
  simp only [Fin.sum_univ_five, sval] at h0 h1 h2 h3 h4
  simp at h1 h2 h3 h4
  funext i
  fin_cases i <;> simp [bary] <;> linarith

/-- **Thm VI.2 (jet cone).** A normalized jet lies in the convex hull of the five moment-curve
vertices `(s,s²,s³,s⁴)`, `s ∈ S_val`, iff all five barycentric coordinates are nonnegative. -/
theorem jet_cone (m : ℕ → ℝ) :
    (∃ l : Fin 5 → ℝ, (∀ i, 0 ≤ l i) ∧ ∑ i, l i = 1 ∧
        ∀ n ∈ ({1, 2, 3, 4} : Finset ℕ), ∑ i, l i * sval i ^ n = m n) ↔
      ∀ i, 0 ≤ bary m i := by
  constructor
  · rintro ⟨l, hl, h0, hm⟩
    rw [← bary_unique m l h0 hm]; exact hl
  · intro h
    exact ⟨bary m, h, (bary_spec m).1, (bary_spec m).2⟩

/-- **Thm VI.2 (pointwise branch recovery).** For any valuation profile
`ε = Σ_{s∈S_val} C_s e^{sx}` (real amplitudes) with `ε(x) ≠ 0`, the branch fractions are the
explicit Lagrange expressions in the normalized 4-jet `𝔪_n = Dⁿε/ε`; if `ε(x) > 0`, all branch
energies are nonnegative iff the five expressions are nonnegative. -/
theorem jet_simplex (C : Fin 5 → ℝ) (x : ℝ) (hε : 0 < E C sval 0 x) :
    (∀ i, frac C sval i x = bary (mom C sval x) i) ∧
    ((∀ i, 0 ≤ C i * Real.exp (sval i * x)) ↔ ∀ i, 0 ≤ bary (mom C sval x) i) := by
  have h0 : ∑ i, frac C sval i x = 1 := by
    have := mom_eq (c := C) (s := sval) x 0
    simp only [pow_zero, one_mul] at this
    rw [← this, mom, div_self hε.ne']
  have hfr : (fun i => frac C sval i x) = bary (mom C sval x) :=
    bary_unique _ _ h0 (fun n _ => by
      rw [mom_eq]; exact sum_congr rfl fun i _ => mul_comm _ _)
  refine ⟨fun i => congrFun hfr i, ?_⟩
  refine forall_congr' fun i => ?_
  rw [← congrFun hfr i]
  simp only [frac]
  exact ⟨fun h => div_nonneg h hε.le, fun h => by
    have := mul_nonneg h hε.le; rwa [div_mul_cancel₀ _ hε.ne'] at this⟩

end JetSimplex

section ProfilePencil
variable {k : ℕ} (c s : Fin k → ℝ)

/-- Derivative Hankel matrices `H₀(x) = [Dⁱ⁺ʲε]`, `H₁(x) = [Dⁱ⁺ʲ⁺¹ε]` of the profile. -/
noncomputable def H0 (x : ℝ) : Matrix (Fin k) (Fin k) ℝ := hankel (fun n => E c s n x) k
noncomputable def H1 (x : ℝ) : Matrix (Fin k) (Fin k) ℝ := hankel (fun n => E c s (n + 1) x) k

theorem H0_eq (x : ℝ) : H0 c s x = hankel (pmoment (fun i => c i * Real.exp (s i * x)) s) k := by
  simp only [H0, E_eq_pmoment]

theorem H1_eq (x : ℝ) :
    H1 c s x = hankel (fun n => pmoment (fun i => c i * Real.exp (s i * x)) s (n + 1)) k := by
  simp only [H1, E_eq_pmoment]

/-- **Thm VI.1 (determinant)**: `det H₀(x) = Δ(s)² ∏_j C_j e^{s_j x}`. -/
theorem det_H0 (x : ℝ) :
    (H0 c s x).det = (∏ i : Fin k, ∏ j ∈ Ioi i, (s j - s i)) ^ 2 * ∏ i, (c i * Real.exp (s i * x)) := by
  rw [H0_eq, det_hankel]; ring

/-- `det H₀(x) = Δ(s)² (∏ C_j) e^{(Σ s_j) x}` (amplitude-free determinant flow). -/
theorem det_H0_exp (x : ℝ) :
    (H0 c s x).det = (∏ i : Fin k, ∏ j ∈ Ioi i, (s j - s i)) ^ 2 * (∏ i, c i) *
      Real.exp ((∑ i, s i) * x) := by
  rw [det_H0, prod_mul_distrib, ← Real.exp_sum, sum_mul]; ring

variable {c s}

/-- **Thm VI.1 (EXACT).** For nonzero amplitudes and distinct dilation weights, at every scale
`x`: `H₀(x)` is invertible, `det(λH₀ − H₁)/det H₀ = ∏ (λ − s_j)` (independent of `x` and of the
amplitudes), and the generalized eigenvalues of the pencil `(H₁, H₀)` are exactly the `s_j`. -/
theorem hankel_pencil_profile (hc : ∀ i, c i ≠ 0) (hs : Function.Injective s) (x : ℝ) :
    (H0 c s x).det ≠ 0 ∧
    (∀ l : ℝ, (l • H0 c s x - H1 c s x).det / (H0 c s x).det = ∏ i, (l - s i)) ∧
    (∀ l : ℝ, (∃ v : Fin k → ℝ, v ≠ 0 ∧ H1 c s x *ᵥ v = l • (H0 c s x *ᵥ v)) ↔ ∃ i, s i = l) := by
  have hw : ∀ i, c i * Real.exp (s i * x) ≠ 0 := fun i => mul_ne_zero (hc i) (Real.exp_pos _).ne'
  refine ⟨?_, fun l => ?_, fun l => ?_⟩
  · rw [H0_eq]; exact det_hankel_ne_zero hs hw
  · rw [H0_eq, H1_eq]; exact det_pencil_div hs hw l
  · rw [H0_eq, H1_eq]; exact pencil_eigen_iff hs hw l

/-- **Cor. (amplitude-free determinant flow)** `D ln|det H₀| = Σ s_j`. -/
theorem hasDerivAt_log_det_H0 (hc : ∀ i, c i ≠ 0) (hs : Function.Injective s) (x : ℝ) :
    HasDerivAt (fun y => Real.log |(H0 c s y).det|) (∑ i, s i) x := by
  set K := (∏ i : Fin k, ∏ j ∈ Ioi i, (s j - s i)) ^ 2 * (∏ i, c i)
  have hK : K ≠ 0 := by
    have h := (hankel_pencil_profile hc hs 0).1
    rw [det_H0_exp] at h
    exact left_ne_zero_of_mul h
  have e : (fun y => Real.log |(H0 c s y).det|) = fun y => Real.log |K| + (∑ i, s i) * y := by
    funext y
    rw [det_H0_exp, abs_mul, Real.abs_exp, Real.log_mul (abs_ne_zero.mpr hK) (Real.exp_pos _).ne',
      Real.log_exp]
  rw [e]
  simpa using ((hasDerivAt_id' x).const_mul (∑ i, s i)).const_add (Real.log |K|)

/-- **Cor. (power-sum checksums)** `tr (H₀⁻¹H₁)ⁿ = Σ s_jⁿ`. -/
theorem trace_K_pow (hc : ∀ i, c i ≠ 0) (hs : Function.Injective s) (x : ℝ) (n : ℕ) :
    (((H0 c s x)⁻¹ * H1 c s x) ^ n).trace = ∑ i, s i ^ n := by
  have hw : ∀ i, c i * Real.exp (s i * x) ≠ 0 := fun i => mul_ne_zero (hc i) (Real.exp_pos _).ne'
  rw [H0_eq, H1_eq]; exact trace_pencil_pow hs hw n

end ProfilePencil

/-- Determinant prefactors `Δ(S)²` for the three principal supports. -/
theorem vandermonde_sq_values :
    (∏ i : Fin 5, ∏ j ∈ Ioi i, (sval j - sval i)) ^ 2 = 82944 ∧
    (∏ i : Fin 4, ∏ j ∈ Ioi i, ((![0, -1, -2, -3] : Fin 4 → ℝ) j - (![0, -1, -2, -3] : Fin 4 → ℝ) i)) ^ 2
      = 144 ∧
    (∏ i : Fin 2, ∏ j ∈ Ioi i, ((![0, -3] : Fin 2 → ℝ) j - (![0, -3] : Fin 2 → ℝ) i)) ^ 2 = 9 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Fin.prod_univ_five, sval]
    rw [show (Ioi (0 : Fin 5)) = {1,2,3,4} by decide, show (Ioi (1 : Fin 5)) = {2,3,4} by decide,
      show (Ioi (2 : Fin 5)) = {3,4} by decide, show (Ioi (3 : Fin 5)) = {4} by decide,
      show (Ioi (4 : Fin 5)) = ∅ by decide]
    simp; norm_num
  · simp only [Fin.prod_univ_four]
    rw [show (Ioi (0 : Fin 4)) = {1,2,3} by decide, show (Ioi (1 : Fin 4)) = {2,3} by decide,
      show (Ioi (2 : Fin 4)) = {3} by decide, show (Ioi (3 : Fin 4)) = ∅ by decide]
    simp; norm_num
  · simp only [Fin.prod_univ_two]
    rw [show (Ioi (0 : Fin 2)) = {1} by decide, show (Ioi (1 : Fin 2)) = ∅ by decide]
    simp; norm_num

/-- Power-sum checksums `(Σs, Σs², Σs³, Σs⁴)` for `S_val` and the boundary support. -/
theorem power_sum_values :
    (∑ i, sval i, ∑ i, sval i ^ 2, ∑ i, sval i ^ 3, ∑ i, sval i ^ 4) = (-5, 15, -35, 99) ∧
    (∑ i, (![0, -1, -2, -3] : Fin 4 → ℝ) i, ∑ i, (![0, -1, -2, -3] : Fin 4 → ℝ) i ^ 2,
      ∑ i, (![0, -1, -2, -3] : Fin 4 → ℝ) i ^ 3, ∑ i, (![0, -1, -2, -3] : Fin 4 → ℝ) i ^ 4)
      = (-6, 14, -36, 98) := by
  constructor <;> simp [Fin.sum_univ_five, Fin.sum_univ_four, sval] <;> norm_num

section Discrete
variable {p : ℕ}

/-- **Thm VI.8 (EXACT, discrete Koopman–Hankel fingerprint).** Samples `y_n = Σ_j d_j r_jⁿ`
with `d_j ≠ 0`, `r_j = e^{s_j h}`, `h ≠ 0`, distinct `s_j`. For every window start `n`, with
`Y₀⁽ⁿ⁾ = [y_{n+i+j}]`, `Y₁⁽ⁿ⁾ = [y_{n+i+j+1}]`: `det(λY₀−Y₁)/det Y₀ = ∏(λ − r_j)`, the
generalized eigenvalues are exactly the `r_j`, `s_j = ln r_j / h`, and
`det Y₀⁽ⁿ⁺¹⁾ / det Y₀⁽ⁿ⁾ = ∏ r_j = exp(h Σ s_j)`. -/
theorem discrete_koopman_hankel (d s : Fin p → ℝ) (h : ℝ) (hd : ∀ j, d j ≠ 0) (hh : h ≠ 0)
    (hs : Function.Injective s) (n : ℕ) :
    let r := fun j => Real.exp (s j * h)
    let y := pmoment d r
    (∀ l : ℝ, (l • hankel (fun m => y (n + m)) p - hankel (fun m => y (n + m + 1)) p).det
        / (hankel (fun m => y (n + m)) p).det = ∏ j, (l - r j)) ∧
    (∀ l : ℝ, (∃ v : Fin p → ℝ, v ≠ 0 ∧
        hankel (fun m => y (n + m + 1)) p *ᵥ v = l • (hankel (fun m => y (n + m)) p *ᵥ v))
        ↔ ∃ j, r j = l) ∧
    (∀ j, Real.log (r j) / h = s j) ∧
    (hankel (fun m => y (n + 1 + m)) p).det / (hankel (fun m => y (n + m)) p).det = ∏ j, r j ∧
    ∏ j, r j = Real.exp (h * ∑ j, s j) := by
  intro r y
  have hr : Function.Injective r := fun a b hab => by
    have := Real.exp_injective hab
    exact hs (mul_right_cancel₀ hh this)
  have hrpos : ∀ j, 0 < r j := fun j => Real.exp_pos _
  have hshift : ∀ n, (fun m => y (n + m)) = pmoment (fun j => d j * r j ^ n) r := by
    intro n; funext m; simp only [y, pmoment, pow_add]; exact sum_congr rfl fun j _ => by ring
  have hshift1 : ∀ n, (fun m => y (n + m + 1)) = fun m => pmoment (fun j => d j * r j ^ n) r (m + 1) := by
    intro n; funext m; rw [add_assoc]; exact congrFun (hshift n) (m + 1)
  have hw : ∀ n j, d j * r j ^ n ≠ 0 := fun n j => mul_ne_zero (hd j) (pow_ne_zero _ (hrpos j).ne')
  refine ⟨fun l => ?_, fun l => ?_, fun j => ?_, ?_, ?_⟩
  · rw [hshift, hshift1]; exact det_pencil_div hr (hw n) l
  · rw [hshift, hshift1]; exact pencil_eigen_iff hr (hw n) l
  · simp only [r, Real.log_exp]; field_simp
  · rw [hshift, hshift, det_hankel, det_hankel]
    have hne : (∏ j, d j * r j ^ n) * (∏ i : Fin p, ∏ j ∈ Ioi i, (r j - r i)) ^ 2 ≠ 0 := by
      have := det_hankel_ne_zero hr (hw n)
      rwa [det_hankel] at this
    rw [div_eq_iff hne]
    rw [show (∏ j, d j * r j ^ (n + 1)) = (∏ j, d j * r j ^ n) * ∏ j, r j by
      rw [← prod_mul_distrib]; exact prod_congr rfl fun j _ => by ring]
    ring
  · simp only [r]; rw [← Real.exp_sum, mul_sum]; exact congrArg _ (sum_congr rfl fun j _ => by ring)

/-- **Lean target of FBS3R-W075#2** (`hankel_pencil_fingerprint`): for positive weights `w` and
distinct nodes `s`, the Hankel pencil `(H₁, H₀)` of the moments `m_n = Σ w_i (e^{s_i})ⁿ` has
`det(λH₀ − H₁)/det H₀ = ∏(λ − e^{s_i})`, and its generalized eigenvalues are exactly the `e^{s_i}`. -/
theorem hankel_pencil_fingerprint (w s : Fin p → ℝ) (hw : ∀ i, 0 < w i)
    (hs : Function.Injective s) :
    (hankel (pmoment w fun i => Real.exp (s i)) p).det ≠ 0 ∧
    (∀ l : ℝ, (l • hankel (pmoment w fun i => Real.exp (s i)) p
        - hankel (fun n => pmoment w (fun i => Real.exp (s i)) (n + 1)) p).det
        / (hankel (pmoment w fun i => Real.exp (s i)) p).det = ∏ i, (l - Real.exp (s i))) ∧
    (∀ l : ℝ, (∃ v : Fin p → ℝ, v ≠ 0 ∧
        hankel (fun n => pmoment w (fun i => Real.exp (s i)) (n + 1)) p *ᵥ v
          = l • (hankel (pmoment w fun i => Real.exp (s i)) p *ᵥ v)) ↔ ∃ i, Real.exp (s i) = l) := by
  have hx : Function.Injective fun i => Real.exp (s i) := fun a b h => hs (Real.exp_injective h)
  have hw' : ∀ i, w i ≠ 0 := fun i => (hw i).ne'
  exact ⟨det_hankel_ne_zero hx hw', det_pencil_div hx hw', pencil_eigen_iff hx hw'⟩

end Discrete

section Invariants
open APEX.Archive.W076
variable {k : ℕ}

/-- `B a = (Σ a_i, Σ s_i a_i)`; its kernel is the space of invariant exponent vectors. -/
noncomputable def Bmat (s : Fin k → ℝ) : Matrix (Fin 2) (Fin k) ℝ := Matrix.of ![fun _ => 1, s]

/-- Exponent vectors `a` with `Σ a_i = 0` and `Σ s_i a_i = 0`. -/
noncomputable def kerB (s : Fin k → ℝ) : Submodule ℝ (Fin k → ℝ) :=
  LinearMap.ker (Matrix.mulVecLin (Bmat s))

theorem mem_kerB (s a : Fin k → ℝ) : a ∈ kerB s ↔ ∑ i, a i = 0 ∧ ∑ i, s i * a i = 0 := by
  simp only [kerB, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro h
    have h0 := congrFun h 0; have h1 := congrFun h 1
    simp [Matrix.mulVec, dotProduct, Bmat] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨h0, h1⟩
    funext j; fin_cases j <;> simp [Matrix.mulVec, dotProduct, Bmat, h0, h1]

/-- `dim ker B = k − 2` for `k ≥ 2` distinct weights. -/
theorem finrank_kerB (s : Fin k → ℝ) (hs : Function.Injective s) (hk : 2 ≤ k) :
    Module.finrank ℝ (kerB s) = k - 2 := by
  set i0 : Fin k := ⟨0, by omega⟩
  set i1 : Fin k := ⟨1, by omega⟩
  have hne : s i1 - s i0 ≠ 0 := sub_ne_zero.mpr fun h => by
    have := hs h; simp [i0, i1, Fin.ext_iff] at this
  have hsurj : Function.Surjective (Matrix.mulVecLin (Bmat s)) := by
    intro t
    set μ := (t 1 - t 0 * s i0) / (s i1 - s i0)
    refine ⟨Pi.single i0 (t 0 - μ) + Pi.single i1 μ, ?_⟩
    have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    funext j; fin_cases j
    · simp [Matrix.mulVec, dotProduct, Bmat, Pi.single_apply, sum_add_distrib]
    · simp [Matrix.mulVec, dotProduct, Bmat, Pi.single_apply, sum_add_distrib, mul_add]
      simp only [μ]; field_simp; ring
  have h := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (Bmat s))
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun,
    Module.finrank_fin_fun] at h
  change Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (Bmat s))) = k - 2
  omega

/-- `(ker B)^⊥ = span{1, s}`: `d ∈ span{1,s}` iff `Σ a_i d_i = 0` for all `a ∈ ker B`. -/
theorem mem_V_iff_orth (s d : Fin k → ℝ) : d ∈ V s ↔ ∀ a ∈ kerB s, ∑ i, a i * d i = 0 := by
  constructor
  · intro hd a ha
    obtain ⟨α, β, rfl⟩ := (mem_V_iff s d).mp hd
    rw [mem_kerB] at ha
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one, mul_add]
    rw [sum_add_distrib, ← sum_mul, ha.1]
    have : ∑ i, a i * (β * s i) = β * ∑ i, s i * a i := by rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    rw [this, ha.2]; ring
  · intro h
    by_contra hd
    obtain ⟨f, hfd, hVf⟩ := Submodule.exists_le_ker_of_notMem hd
    set a : Fin k → ℝ := fun i => f (Pi.single i 1)
    have hf : ∀ v, f v = ∑ i, a i * v i := by
      intro v
      conv_lhs => rw [show v = ∑ i, v i • Pi.single i (1 : ℝ) by
        funext j; simp [Pi.single_apply]]
      rw [map_sum]; exact sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
    have h1 : (fun _ => (1 : ℝ)) ∈ V s := Submodule.subset_span ⟨0, rfl⟩
    have h2 : s ∈ V s := Submodule.subset_span ⟨1, rfl⟩
    have ha : a ∈ kerB s := by
      rw [mem_kerB]
      constructor
      · have := hVf h1; rw [LinearMap.mem_ker, hf] at this; simpa using this
      · have := hVf h2; rw [LinearMap.mem_ker, hf] at this
        rw [← this]; exact sum_congr rfl fun i _ => mul_comm _ _
    exact hfd (by rw [hf]; exact h a ha)

/-- Positive monomial `I_a(c) = ∏ c_i^{a_i}`. -/
noncomputable def mono (a c : Fin k → ℝ) : ℝ := ∏ i, c i ^ a i

theorem log_mono (a c : Fin k → ℝ) (hc : ∀ i, 0 < c i) :
    Real.log (mono a c) = ∑ i, a i * Real.log (c i) := by
  rw [mono, Real.log_prod (fun i _ => (Real.rpow_pos_of_pos (hc i) _).ne')]
  exact sum_congr rfl fun i _ => Real.log_rpow (hc i) _

theorem mono_pos (a c : Fin k → ℝ) (hc : ∀ i, 0 < c i) : 0 < mono a c :=
  prod_pos fun i _ => Real.rpow_pos_of_pos (hc i) _

theorem mono_eq_iff (a c c' : Fin k → ℝ) (hc : ∀ i, 0 < c i) (hc' : ∀ i, 0 < c' i) :
    mono a c = mono a c' ↔ ∑ i, a i * (logv c' - logv c) i = 0 := by
  simp only [Pi.sub_apply, logv, mul_sub, sum_sub_distrib]
  constructor
  · intro h
    have := congrArg Real.log h
    rw [log_mono a c hc, log_mono a c' hc'] at this
    linarith
  · intro h
    apply Real.log_injOn_pos (mono_pos a c hc) (mono_pos a c' hc')
    show Real.log (mono a c) = Real.log (mono a c')
    rw [log_mono a c hc, log_mono a c' hc']
    linarith

/-- **Thm VI.6 (monomial completeness).** For positive coefficient vectors, all invariant
monomials `I_a`, `a ∈ ker B`, agree iff the vectors lie on the same `(α,β)`-orbit. -/
theorem mono_complete (s c c' : Fin k → ℝ) (hc : ∀ i, 0 < c i) (hc' : ∀ i, 0 < c' i) :
    (∀ a ∈ kerB s, mono a c = mono a c') ↔ ∃ α β, act s α β c = c' := by
  rw [orbit_iff s c c' hc hc', mem_V_iff_orth]
  exact forall₂_congr fun a _ => mono_eq_iff a c c' hc hc'

/-- **Thm VI.6 (any basis).** If `a⁽¹⁾,…,a⁽ʳ⁾` span `ker B`, the `r` monomials `I_{a⁽ʲ⁾}`
separate the orbits; and every orbit-invariant function factors through them. -/
theorem basis_mono_complete (s : Fin k → ℝ) {r : ℕ} (a : Fin r → Fin k → ℝ)
    (ha : Submodule.span ℝ (Set.range a) = kerB s) (c c' : Fin k → ℝ) (hc : ∀ i, 0 < c i)
    (hc' : ∀ i, 0 < c' i) :
    (∀ j, mono (a j) c = mono (a j) c') ↔ ∃ α β, act s α β c = c' := by
  rw [← mono_complete s c c' hc hc']
  constructor
  · intro h b hb
    set d := logv c' - logv c
    let g : (Fin k → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun b => ∑ i, b i * d i
        map_add' := fun x y => by simp [add_mul, sum_add_distrib]
        map_smul' := fun t x => by simp [mul_sum, mul_assoc] }
    have hle : Submodule.span ℝ (Set.range a) ≤ LinearMap.ker g := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact (mono_eq_iff _ c c' hc hc').mp (h j)
    rw [← ha] at hb
    exact (mono_eq_iff b c c' hc hc').mpr (hle hb)
  · intro h j
    exact h (a j) (ha ▸ Submodule.subset_span ⟨j, rfl⟩)

theorem invariant_factors (s : Fin k → ℝ) {r : ℕ} (a : Fin r → Fin k → ℝ)
    (ha : Submodule.span ℝ (Set.range a) = kerB s) {X : Type*} [Nonempty X] (f : Pos k → X)
    (hf : ∀ c c' : Pos k, SameOrbit s c c' → f c = f c') :
    ∃ g : (Fin r → ℝ) → X, ∀ c : Pos k, f c = g (fun j => mono (a j) c.1) := by
  classical
  refine ⟨Function.extend (fun c : Pos k => fun j => mono (a j) c.1) f (fun _ => Classical.arbitrary X),
    fun c => ?_⟩
  have hft : Function.FactorsThrough f (fun c : Pos k => fun j => mono (a j) c.1) := by
    intro c c' hcc
    exact hf c c' ((basis_mono_complete s a ha c.1 c'.1 c.2 c'.2).mp fun j => congrFun hcc j)
  exact (hft.extend_apply _ c).symm

/-- Triple cross-ratio exponent vectors lie in `ker B` (so `Q_{ijℓ}` are invariants). -/
theorem triple_mem_kerB (s : Fin k → ℝ) (i j l : Fin k) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    (Pi.single i (s l - s j) + Pi.single j (s i - s l) + Pi.single l (s j - s i) : Fin k → ℝ)
      ∈ kerB s := by
  rw [mem_kerB]
  simp only [Pi.add_apply, sum_add_distrib, mul_add, Pi.single_apply, sum_ite_eq', mem_univ,
    if_true, mul_ite, mul_zero]
  constructor <;> ring

/-- **Thm VI.7 (replicator first integrals).** For `a ∈ ker B`, the monomial
`∏ π_i(x)^{a_i}` in the branch fractions is constant along the dilation flow (equal to
`∏ c_i^{a_i}`); the space of such exponents has dimension `k − 2`. -/
theorem replicator_integral (hk : 0 < k) {c s : Fin k → ℝ} (hc : ∀ i, 0 < c i) (a : Fin k → ℝ)
    (ha : a ∈ kerB s) (x : ℝ) : mono a (fun i => frac c s i x) = mono a c := by
  rw [mem_kerB] at ha
  have hp : ∀ i, 0 < frac c s i x := fun i => frac_pos hk hc i x
  apply Real.log_injOn_pos (mono_pos a _ hp) (mono_pos a c hc)
  show Real.log (mono a fun i => frac c s i x) = Real.log (mono a c)
  rw [log_mono a _ hp, log_mono a c hc]
  have e : ∀ i, Real.log (frac c s i x) = Real.log (c i) + s i * x - Real.log (E c s 0 x) := by
    intro i
    rw [frac, Real.log_div (mul_pos (hc i) (Real.exp_pos _)).ne' (E0_pos hk hc x).ne',
      Real.log_mul (hc i).ne' (Real.exp_pos _).ne', Real.log_exp]
  simp only [e, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, ← sum_mul]
  rw [ha.1]
  have : ∑ i, a i * (s i * x) = (∑ i, s i * a i) * x := by
    rw [sum_mul]; exact sum_congr rfl fun i _ => by ring
  rw [this, ha.2]; ring

/-- **Cor. (pairwise log-odds rigidity)** `ln(π_j/π_i) = ln(c_j/c_i) + (s_j − s_i) x`. -/
theorem log_odds (hk : 0 < k) {c s : Fin k → ℝ} (hc : ∀ i, 0 < c i) (i j : Fin k) (x : ℝ) :
    Real.log (frac c s j x / frac c s i x) = Real.log (c j / c i) + (s j - s i) * x := by
  have h0 := (E0_pos (s := s) hk hc x).ne'
  rw [show frac c s j x / frac c s i x = (c j / c i) * Real.exp ((s j - s i) * x) by
    simp only [frac]; rw [sub_mul, Real.exp_sub]; field_simp]
  rw [Real.log_mul (div_pos (hc j) (hc i)).ne' (Real.exp_pos _).ne', Real.log_exp]

end Invariants

section CrossRatio

/-- Adjacent cross-ratio `Q_n = c_{n+1} c_{n−1} / c_n²`. -/
noncomputable def Q (c : ℕ → ℝ) (n : ℕ) : ℝ := c (n + 1) * c (n - 1) / c n ^ 2

/-- `DQ_s = 0`: for branch energies `ε_n(x) = C_n e^{(s₀+n)x}`, `Q` is scale independent. -/
theorem Q_branch_const (C : ℕ → ℝ) (s0 x : ℝ) {n : ℕ} (hn : 1 ≤ n) (hC : C n ≠ 0) :
    Q (fun m => C m * Real.exp ((s0 + m) * x)) n = Q C n := by
  simp only [Q]
  have e : Real.exp ((s0 + ((n + 1 : ℕ) : ℝ)) * x) * Real.exp ((s0 + ((n - 1 : ℕ) : ℝ)) * x)
      = Real.exp ((s0 + (n : ℝ)) * x) ^ 2 := by
    rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; push_cast [Nat.cast_sub hn]; ring
  have hE := (Real.exp_pos ((s0 + (n : ℝ)) * x)).ne'
  rw [div_eq_div_iff (by positivity) (by positivity)]
  linear_combination (C (n + 1) * C (n - 1) * C n ^ 2) * e

/-- **Thm VI.5 (EXACT).** On a consecutive positive support `s₀, s₀+1, …, s₀+k−1` (`k ≥ 2`),
two positive coefficient vectors have the same `k−2` adjacent cross-ratios `Q_n`
(`1 ≤ n ≤ k−2`) iff they lie on the same reference-change orbit `c_n ↦ e^{α+β(s₀+n)} c_n`. -/
theorem crossratio_complete (k : ℕ) (s0 : ℝ) (c c' : ℕ → ℝ) (hc : ∀ n < k, 0 < c n)
    (hc' : ∀ n < k, 0 < c' n) :
    (∀ n, 1 ≤ n → n + 1 < k → Q c n = Q c' n) ↔
      ∃ α β : ℝ, ∀ n < k, c' n = Real.exp (α + β * (s0 + n)) * c n := by
  set u : ℕ → ℝ := fun n => Real.log (c' n) - Real.log (c n)
  have hlogQ : ∀ (e : ℕ → ℝ), (∀ n < k, 0 < e n) → ∀ n, 1 ≤ n → n + 1 < k →
      Real.log (Q e n) = Real.log (e (n + 1)) + Real.log (e (n - 1)) - 2 * Real.log (e n) := by
    intro e he n h1 h2
    rw [Q, Real.log_div (mul_pos (he _ h2) (he _ (by omega))).ne' (pow_pos (he n (by omega)) 2).ne',
      Real.log_mul (he _ h2).ne' (he _ (by omega)).ne', Real.log_pow]; push_cast; ring
  have hQpos : ∀ (e : ℕ → ℝ), (∀ n < k, 0 < e n) → ∀ n, 1 ≤ n → n + 1 < k → 0 < Q e n :=
    fun e he n h1 h2 => div_pos (mul_pos (he _ h2) (he _ (by omega))) (pow_pos (he n (by omega)) 2)
  constructor
  · intro h
    have hrec : ∀ n, n + 2 < k → u (n + 2) = 2 * u (n + 1) - u n := by
      intro n hn
      have := congrArg Real.log (h (n + 1) (by omega) (by omega))
      rw [hlogQ c hc _ (by omega) (by omega), hlogQ c' hc' _ (by omega) (by omega)] at this
      simp only [u, show n + 1 + 1 = n + 2 from rfl, show n + 1 - 1 = n from rfl] at this ⊢
      linarith
    have hlin : ∀ n, n < k → u n = u 0 + n * (u 1 - u 0) := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro hn
        rcases n with _ | _ | n
        · simp
        · simp
        · rw [hrec n hn, ih (n + 1) (by omega) (by omega), ih n (by omega) (by omega)]
          push_cast; ring
    refine ⟨u 0 - (u 1 - u 0) * s0, u 1 - u 0, fun n hn => ?_⟩
    have : u 0 - (u 1 - u 0) * s0 + (u 1 - u 0) * (s0 + n) = u n := by rw [hlin n hn]; ring
    rw [this]
    simp only [u]
    rw [Real.exp_sub, Real.exp_log (hc' n hn), Real.exp_log (hc n hn)]
    field_simp [(hc n hn).ne']
  · rintro ⟨α, β, h⟩ n h1 h2
    simp only [Q]
    rw [h _ h2, h _ (by omega), h n (by omega)]
    have e : Real.exp (α + β * (s0 + ((n + 1 : ℕ) : ℝ))) * Real.exp (α + β * (s0 + ((n - 1 : ℕ) : ℝ)))
        = Real.exp (α + β * (s0 + n)) ^ 2 := by
      rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; push_cast [Nat.cast_sub h1]; ring
    have hE := (Real.exp_pos (α + β * (s0 + n))).ne'
    have := hc n (by omega)
    rw [div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-(c (n + 1) * c (n - 1) * c n ^ 2)) * e

end CrossRatio

section Inertia
variable {p : ℕ}

/-- `y ↦` coordinate subspace spanned by `e_i`, `i ∈ S`. -/
noncomputable def coordSub (S : Finset (Fin p)) : Submodule ℝ (Fin p → ℝ) :=
  Submodule.span ℝ (Set.range fun i : S => (Pi.single (i : Fin p) (1 : ℝ) : Fin p → ℝ))

theorem finrank_coordSub (S : Finset (Fin p)) : Module.finrank ℝ (coordSub S) = S.card := by
  have hli : LinearIndependent ℝ (fun i : S => (Pi.single (i : Fin p) (1 : ℝ) : Fin p → ℝ)) := by
    have := (Pi.basisFun ℝ (Fin p)).linearIndependent.comp (fun i : S => (i : Fin p))
      Subtype.val_injective
    simpa [Function.comp_def] using this
  rw [coordSub, finrank_span_eq_card hli, Fintype.card_coe]

theorem coordSub_vanish {S : Finset (Fin p)} {y : Fin p → ℝ} (hy : y ∈ coordSub S) :
    ∀ i ∉ S, y i = 0 := by
  intro i hi
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨j, rfl⟩ := hz
    have : (j : Fin p) ≠ i := fun h => hi (h ▸ j.2)
    simp [Pi.single_apply, Ne.symm this]
  | zero => rfl
  | add a b _ _ ha hb => simp [ha, hb]
  | smul r a _ ha => simp [ha]

/-- The Hankel quadratic form is the diagonal form in the Vandermonde coordinates `y = V v`. -/
theorem hankel_qform (w x : Fin p → ℝ) (v : Fin p → ℝ) :
    v ⬝ᵥ (hankel (pmoment w x) p *ᵥ v) = ∑ i, w i * (vand x *ᵥ v) i ^ 2 := by
  rw [hankel_eq_vand, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp only [dotProduct, mulVec_diagonal]
  exact sum_congr rfl fun i _ => by ring

/-- Positive-definite subspaces of the quadratic form of `H`. -/
def PosSub (H : Matrix (Fin p) (Fin p) ℝ) (U : Submodule ℝ (Fin p → ℝ)) : Prop :=
  ∀ v ∈ U, v ≠ 0 → 0 < v ⬝ᵥ (H *ᵥ v)

/-- **Sylvester-type positive index**: for distinct nodes, the maximal dimension of a
positive-definite subspace of `H₀ = [Σ_j w_j x_j^{i+l}]` equals `#{j : w_j > 0}`. -/
theorem hankel_pos_index (w x : Fin p → ℝ) (hx : Function.Injective x) :
    (∃ U, PosSub (hankel (pmoment w x) p) U ∧
        Module.finrank ℝ U = (univ.filter fun i => 0 < w i).card) ∧
    ∀ U, PosSub (hankel (pmoment w x) p) U →
        Module.finrank ℝ U ≤ (univ.filter fun i => 0 < w i).card := by
  classical
  set P := univ.filter fun i => 0 < w i
  have hinj : Function.Injective (Matrix.mulVecLin (vand x)) := by
    intro a b hab
    have : vand x *ᵥ (a - b) = 0 := by
      rw [mulVec_sub]; exact sub_eq_zero.mpr hab
    exact sub_eq_zero.mp (Matrix.eq_zero_of_mulVec_eq_zero (det_vand_ne_zero hx) this)
  set e := LinearEquiv.ofInjectiveEndo (Matrix.mulVecLin (vand x)) hinj
  have he : ∀ v, e v = vand x *ᵥ v := fun v => rfl
  have hmem : ∀ (W : Submodule ℝ (Fin p → ℝ)) v, v ∈ W.map e.symm.toLinearMap ↔ vand x *ᵥ v ∈ W := by
    intro W v
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_symm, he]
  have hrank : ∀ W : Submodule ℝ (Fin p → ℝ),
      Module.finrank ℝ (W.map e.symm.toLinearMap) = Module.finrank ℝ W :=
    fun W => LinearEquiv.finrank_map_eq e.symm W
  refine ⟨⟨(coordSub P).map e.symm.toLinearMap, fun v hv hv0 => ?_, by
    rw [hrank, finrank_coordSub]⟩, fun U hU => ?_⟩
  · rw [hmem] at hv
    have hvan := coordSub_vanish hv
    rw [hankel_qform]
    have hy0 : vand x *ᵥ v ≠ 0 := fun h => hv0 (hinj (by
      show vand x *ᵥ v = vand x *ᵥ 0; rw [h, mulVec_zero]))
    obtain ⟨i, hi⟩ : ∃ i, (vand x *ᵥ v) i ≠ 0 := by
      by_contra h; exact hy0 (funext fun i => by by_contra hi; exact h ⟨i, hi⟩)
    have hiP : i ∈ P := by by_contra h; exact hi (hvan i h)
    refine sum_pos' (fun j _ => ?_) ⟨i, mem_univ _, ?_⟩
    · by_cases hj : j ∈ P
      · exact mul_nonneg (mem_filter.mp hj).2.le (sq_nonneg _)
      · rw [hvan j hj]; simp
    · exact mul_pos (mem_filter.mp hiP).2 (by positivity)
  · by_contra hlt
    replace hlt := not_le.mp hlt
    set N := (coordSub (univ \ P)).map e.symm.toLinearMap
    have hN : Module.finrank ℝ N = p - P.card := by
      rw [hrank, finrank_coordSub, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    have hP : P.card ≤ p := by simpa using card_le_univ P
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq U N
    have h2 : Module.finrank ℝ ↥(U ⊔ N) ≤ p := by
      have := Submodule.finrank_le (U ⊔ N); simpa using this
    have hpos : 0 < Module.finrank ℝ ↥(U ⊓ N) := by omega
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := U ⊓ N)
      (fun h => by rw [h, finrank_bot] at hpos; exact lt_irrefl _ hpos)
    have hvU := (Submodule.mem_inf.mp hv).1
    have hvN := (Submodule.mem_inf.mp hv).2
    rw [hmem] at hvN
    have hvan := coordSub_vanish hvN
    have hq := hU v hvU hv0
    rw [hankel_qform] at hq
    have : ∑ i, w i * (vand x *ᵥ v) i ^ 2 ≤ 0 := sum_nonpos fun j _ => by
      by_cases hj : j ∈ P
      · rw [hvan j (by simp [hj])]; simp
      · exact mul_nonpos_of_nonpos_of_nonneg (by simpa [P] using hj) (sq_nonneg _)
    linarith

/-- **Thm VI.4 (EXACT, Hankel inertia).** For distinct nodes and nonzero weights, `H₀` is
nondegenerate (`ν₀ = 0`), its positive index (max. dimension of a positive-definite subspace)
is `#{w_j > 0}` and its negative index is `#{w_j < 0}`. -/
theorem hankel_inertia (w x : Fin p → ℝ) (hx : Function.Injective x) (hw : ∀ i, w i ≠ 0) :
    (hankel (pmoment w x) p).det ≠ 0 ∧
    (∃ U, PosSub (hankel (pmoment w x) p) U ∧
        Module.finrank ℝ U = (univ.filter fun i => 0 < w i).card) ∧
    (∀ U, PosSub (hankel (pmoment w x) p) U →
        Module.finrank ℝ U ≤ (univ.filter fun i => 0 < w i).card) ∧
    (∃ U, PosSub (-hankel (pmoment w x) p) U ∧
        Module.finrank ℝ U = (univ.filter fun i => w i < 0).card) ∧
    (∀ U, PosSub (-hankel (pmoment w x) p) U →
        Module.finrank ℝ U ≤ (univ.filter fun i => w i < 0).card) := by
  have hneg : -hankel (pmoment w x) p = hankel (pmoment (-w) x) p := by
    ext i j; simp [hankel, pmoment, sum_neg_distrib]
  have h1 := hankel_pos_index w x hx
  have h2 := hankel_pos_index (-w) x hx
  simp only [Pi.neg_apply, neg_pos] at h2
  rw [hneg]
  exact ⟨det_hankel_ne_zero hx hw, h1.1, h1.2, h2.1, h2.2⟩

/-- `H₀ ≻ 0` iff all weights are positive (for distinct nodes). -/
theorem hankel_posDef_iff (w x : Fin p → ℝ) (hx : Function.Injective x) :
    PosSub (hankel (pmoment w x) p) ⊤ ↔ ∀ i, 0 < w i := by
  classical
  constructor
  · intro h
    have := (hankel_pos_index w x hx).2 ⊤ h
    rw [finrank_top, Module.finrank_fin_fun] at this
    have hc : (univ.filter fun i => 0 < w i).card = p :=
      le_antisymm (by simpa using card_le_univ (univ.filter fun i => 0 < w i)) this
    intro i
    have : univ.filter (fun i => 0 < w i) = univ := eq_univ_of_card _ (by simpa using hc)
    have hi : i ∈ univ.filter (fun i => 0 < w i) := by rw [this]; exact mem_univ i
    exact (mem_filter.mp hi).2
  · intro h v _ hv0
    obtain ⟨U, hU, hd⟩ := (hankel_pos_index w x hx).1
    have : univ.filter (fun i => 0 < w i) = univ := filter_true_of_mem fun i _ => h i
    rw [this, card_univ, Fintype.card_fin] at hd
    have hUt : U = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [hd, Module.finrank_fin_fun])
    exact hU v (hUt ▸ Submodule.mem_top) hv0

end Inertia

section Asymptotics
open Filter Topology MeasureTheory

theorem cumulant_pointmass (b : ℝ) (n : ℕ) :
    cumulant (fun n => b ^ n) n = if n = 1 then b else 0 := by
  have h := cumulant_unique (fun n => b ^ n) (fun n => if n = 1 then b else 0) (by simp) (by simp)
    (fun n => by
      rw [sum_range_succ']
      simp
      ring)
  exact (congrFun h n).symm

/-- Crude moment-to-cumulant bound constants. -/
def Cb (G : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => G ^ (n + 1) + ∑ j : Fin n, (n.choose j : ℝ) * Cb G (j + 1) * G ^ (n - j)
decreasing_by omega

theorem Cb_succ (G : ℝ) (n : ℕ) :
    Cb G (n + 1) = G ^ (n + 1) + ∑ j ∈ range n, (n.choose j : ℝ) * Cb G (j + 1) * G ^ (n - j) := by
  rw [Cb, Fin.sum_univ_eq_sum_range (fun j => (n.choose j : ℝ) * Cb G (j + 1) * G ^ (n - j))]

theorem Cb_nonneg {G : ℝ} (hG : 0 ≤ G) (n : ℕ) : 0 ≤ Cb G n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simp [Cb]
    · rw [Cb_succ]
      exact add_nonneg (pow_nonneg hG _) (sum_nonneg fun j hj => mul_nonneg (mul_nonneg
        (Nat.cast_nonneg _) (ih _ (by simp at hj; omega))) (pow_nonneg hG _))

/-- If all moments of order `≥ 1` satisfy `|m_a| ≤ Gᵃ τ` with `0 ≤ τ ≤ 1`, then
`|κ_n| ≤ Cb_n τ`. -/
theorem abs_cumulant_le {G τ : ℝ} (hG : 0 ≤ G) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) (m : ℕ → ℝ)
    (hm : ∀ a, 1 ≤ a → |m a| ≤ G ^ a * τ) (n : ℕ) : |cumulant m n| ≤ Cb G n * τ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · simp [Cb]
    · rw [cumulant_succ, Cb_succ, add_mul, sum_mul]
      refine (abs_sub _ _).trans (add_le_add (hm _ (by omega))
        ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)))
      have hj' : j < n := by simpa using hj
      have hκ := ih (j + 1) (by omega)
      have hmj := hm (n - j) (by omega)
      have hCb := Cb_nonneg hG (j + 1)
      rw [abs_mul, abs_mul, Nat.abs_cast]
      have h1 : |cumulant m (j + 1)| * |m (n - j)| ≤ (Cb G (j + 1) * τ) * (G ^ (n - j) * τ) :=
        mul_le_mul hκ hmj (abs_nonneg _) (mul_nonneg hCb hτ0)
      have hP : 0 ≤ Cb G (j + 1) * G ^ (n - j) := mul_nonneg hCb (pow_nonneg hG _)
      have h2 : (Cb G (j + 1) * τ) * (G ^ (n - j) * τ) ≤ Cb G (j + 1) * G ^ (n - j) * τ := by
        nlinarith [mul_nonneg hP hτ0]
      calc (n.choose j : ℝ) * |cumulant m (j + 1)| * |m (n - j)|
          = (n.choose j : ℝ) * (|cumulant m (j + 1)| * |m (n - j)|) := by ring
        _ ≤ (n.choose j : ℝ) * (Cb G (j + 1) * G ^ (n - j) * τ) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (Nat.cast_nonneg _)
        _ = _ := by ring

variable {k : ℕ} {c s : Fin k → ℝ}

/-- Moments of `π(x)` centred at the anchor weight `s_t`. -/
noncomputable def mt (c s : Fin k → ℝ) (t : Fin k) (x : ℝ) (a : ℕ) : ℝ :=
  ∑ i, (s i - s t) ^ a * frac c s i x

/-- Mass of the non-anchor branches, `1 − π_t`. -/
noncomputable def tail (c s : Fin k → ℝ) (t : Fin k) (x : ℝ) : ℝ := ∑ i ∈ univ.erase t, frac c s i x

/-- Exponential majorant of the tail. -/
noncomputable def Tmaj (c s : Fin k → ℝ) (t : Fin k) (x : ℝ) : ℝ :=
  ∑ i ∈ univ.erase t, c i / c t * Real.exp ((s i - s t) * x)

noncomputable def Gs (s : Fin k → ℝ) (t : Fin k) : ℝ := ∑ j, |s j - s t|

theorem Gs_nonneg (s : Fin k → ℝ) (t : Fin k) : 0 ≤ Gs s t :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem mt_eq_bconv (c s : Fin k → ℝ) (t : Fin k) (x : ℝ) :
    mt c s t x = bconv (mom c s x) (fun n => (-s t) ^ n) := by
  funext n
  simp only [mt, bconv, mom_eq, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sub_eq_add_neg, add_pow, sum_mul]
  exact sum_congr rfl fun j _ => by ring

theorem cumulant_shift (hk : 0 < k) (hc : ∀ i, 0 < c i) (t : Fin k) (x : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    cumulant (mom c s x) n = cumulant (mt c s t x) n := by
  have hm0 : mom c s x 0 = 1 := div_self (E0_pos (s := s) hk hc x).ne'
  rw [mt_eq_bconv, cumulant_bconv _ _ hm0 (by simp), Pi.add_apply, cumulant_pointmass,
    if_neg (by omega), add_zero]

theorem tail_eq (hk : 0 < k) (hc : ∀ i, 0 < c i) (t : Fin k) (x : ℝ) :
    tail c s t x = 1 - frac c s t x := by
  rw [tail, ← sum_frac (s := s) hk hc x, ← add_sum_erase _ _ (mem_univ t)]; ring

theorem tail_nonneg (hc : ∀ i, 0 < c i) (hk : 0 < k) (t : Fin k) (x : ℝ) : 0 ≤ tail c s t x :=
  sum_nonneg fun i _ => (frac_pos hk hc i x).le

theorem tail_le_one (hk : 0 < k) (hc : ∀ i, 0 < c i) (t : Fin k) (x : ℝ) : tail c s t x ≤ 1 := by
  rw [tail_eq hk hc]; linarith [frac_pos (s := s) hk hc t x]

theorem abs_mt_le (hk : 0 < k) (hc : ∀ i, 0 < c i) (t : Fin k) (x : ℝ) {a : ℕ} (ha : 1 ≤ a) :
    |mt c s t x a| ≤ Gs s t ^ a * tail c s t x := by
  have h0 : (fun i => (s i - s t) ^ a * frac c s i x) t = 0 := by
    simp only [sub_self, zero_pow (show a ≠ 0 by omega), zero_mul]
  rw [mt, ← Finset.sum_erase univ (f := fun i => (s i - s t) ^ a * frac c s i x) (a := t) h0, tail,
    mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_pow, abs_of_pos (frac_pos hk hc i x)]
  have : |s i - s t| ≤ Gs s t := single_le_sum (f := fun j => |s j - s t|)
    (fun j _ => abs_nonneg _) (mem_univ i)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) this a)
    (frac_pos hk hc i x).le

/-- Uniform tail bound for the higher cumulants: `|κ_n(x)| ≤ Cb_n · (1 − π_t(x))`, `n ≥ 2`. -/
theorem abs_kap_le (hk : 0 < k) (hc : ∀ i, 0 < c i) (t : Fin k) {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    |kap c s n x| ≤ Cb (Gs s t) n * tail c s t x := by
  rw [kap_eq_cumulant hk hc x (by omega), cumulant_shift hk hc t x hn]
  exact abs_cumulant_le (G := Gs s t) (τ := tail c s t x) (Gs_nonneg s t) (tail_nonneg hc hk t x)
    (tail_le_one hk hc t x) (mt c s t x) (fun a ha => abs_mt_le hk hc t x ha) n

theorem abs_kap1_sub_le (hk : 0 < k) (hc : ∀ i, 0 < c i) (t : Fin k) (x : ℝ) :
    |kap c s 1 x - s t| ≤ Gs s t * tail c s t x := by
  have e : kap c s 1 x - s t = mt c s t x 1 := by
    rw [kap_one hk hc, mom_eq, mt]
    have h1 := sum_frac (s := s) hk hc x
    simp only [pow_one, sub_mul, sum_sub_distrib, ← mul_sum, h1, mul_one]
  rw [e]; simpa using abs_mt_le hk hc t x le_rfl

theorem tail_le_Tmaj (hk : 0 < k) (hc : ∀ i, 0 < c i) (t : Fin k) (x : ℝ) :
    tail c s t x ≤ Tmaj c s t x := by
  refine sum_le_sum fun i _ => ?_
  have hε : c t * Real.exp (s t * x) ≤ E c s 0 x := by
    have := single_le_sum (f := fun j => c j * s j ^ 0 * Real.exp (s j * x))
      (fun j _ => by simp only [pow_zero, mul_one]; exact (mul_pos (hc j) (Real.exp_pos _)).le)
      (mem_univ t)
    simpa [E] using this
  have hpos : 0 < c t * Real.exp (s t * x) := mul_pos (hc t) (Real.exp_pos _)
  calc frac c s i x = c i * Real.exp (s i * x) / E c s 0 x := rfl
    _ ≤ c i * Real.exp (s i * x) / (c t * Real.exp (s t * x)) :=
        div_le_div_of_nonneg_left (mul_pos (hc i) (Real.exp_pos _)).le hpos hε
    _ = c i / c t * Real.exp ((s i - s t) * x) := by
        rw [sub_mul, Real.exp_sub]; field_simp [(hc t).ne']

theorem Tmaj_top {t : Fin k} (ht : ∀ i ≠ t, s i < s t) :
    Tendsto (Tmaj c s t) atTop (𝓝 0) ∧ IntegrableOn (Tmaj c s t) (Set.Ioi 0) := by
  constructor
  · rw [show (0 : ℝ) = ∑ i ∈ univ.erase t, c i / c t * 0 by simp]
    refine tendsto_finsetSum _ fun i hi => (Tendsto.const_mul _ ?_)
    exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
      (sub_neg.mpr (ht i (ne_of_mem_erase hi))) |>.congr fun x => by simp [mul_comm])
  · unfold Tmaj
    refine integrable_finsetSum _ fun i hi => ?_
    exact (integrableOn_exp_mul_Ioi (sub_neg.mpr (ht i (ne_of_mem_erase hi))) 0).const_mul _

theorem Tmaj_bot {t : Fin k} (hb : ∀ i ≠ t, s t < s i) :
    Tendsto (Tmaj c s t) atBot (𝓝 0) ∧ IntegrableOn (Tmaj c s t) (Set.Iic 0) := by
  constructor
  · rw [show (0 : ℝ) = ∑ i ∈ univ.erase t, c i / c t * 0 by simp]
    refine tendsto_finsetSum _ fun i hi => (Tendsto.const_mul _ ?_)
    exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot
      (sub_pos.mpr (hb i (ne_of_mem_erase hi))) |>.congr fun x => by simp [mul_comm])
  · unfold Tmaj
    refine integrable_finsetSum _ fun i hi => ?_
    exact (integrableOn_exp_mul_Iic (sub_pos.mpr (hb i (ne_of_mem_erase hi))) 0).const_mul _

end Asymptotics

section SumRules
open Filter Topology MeasureTheory
variable {k : ℕ} {c s : Fin k → ℝ}

theorem continuous_kap (hk : 0 < k) (hc : ∀ i, 0 < c i) (n : ℕ) : Continuous (kap c s n) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_kap hk hc n x).continuousAt

theorem tendsto_kap1_atTop (hk : 0 < k) (hc : ∀ i, 0 < c i) {t : Fin k} (ht : ∀ i ≠ t, s i < s t) :
    Tendsto (kap c s 1) atTop (𝓝 (s t)) := by
  have hT := (Tmaj_top (c := c) ht).1
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun x => norm_nonneg _) (fun x => ?_) (by simpa using hT.const_mul (Gs s t))
  rw [Real.norm_eq_abs]
  exact (abs_kap1_sub_le hk hc t x).trans
    (mul_le_mul_of_nonneg_left (tail_le_Tmaj hk hc t x) (Gs_nonneg s t))

theorem tendsto_kap1_atBot (hk : 0 < k) (hc : ∀ i, 0 < c i) {t : Fin k} (hb : ∀ i ≠ t, s t < s i) :
    Tendsto (kap c s 1) atBot (𝓝 (s t)) := by
  have hT := (Tmaj_bot (c := c) hb).1
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun x => norm_nonneg _) (fun x => ?_) (by simpa using hT.const_mul (Gs s t))
  rw [Real.norm_eq_abs]
  exact (abs_kap1_sub_le hk hc t x).trans
    (mul_le_mul_of_nonneg_left (tail_le_Tmaj hk hc t x) (Gs_nonneg s t))

theorem tendsto_kap_atTop (hk : 0 < k) (hc : ∀ i, 0 < c i) {t : Fin k} (ht : ∀ i ≠ t, s i < s t)
    {n : ℕ} (hn : 2 ≤ n) : Tendsto (kap c s n) atTop (𝓝 0) := by
  have hT := (Tmaj_top (c := c) ht).1
  refine squeeze_zero_norm (fun x => ?_) (by simpa using hT.const_mul (Cb (Gs s t) n))
  rw [Real.norm_eq_abs]
  exact (abs_kap_le hk hc t hn x).trans
    (mul_le_mul_of_nonneg_left (tail_le_Tmaj hk hc t x) (Cb_nonneg (Gs_nonneg s t) n))

theorem tendsto_kap_atBot (hk : 0 < k) (hc : ∀ i, 0 < c i) {t : Fin k} (hb : ∀ i ≠ t, s t < s i)
    {n : ℕ} (hn : 2 ≤ n) : Tendsto (kap c s n) atBot (𝓝 0) := by
  have hT := (Tmaj_bot (c := c) hb).1
  refine squeeze_zero_norm (fun x => ?_) (by simpa using hT.const_mul (Cb (Gs s t) n))
  rw [Real.norm_eq_abs]
  exact (abs_kap_le hk hc t hn x).trans
    (mul_le_mul_of_nonneg_left (tail_le_Tmaj hk hc t x) (Cb_nonneg (Gs_nonneg s t) n))

/-- Absolute integrability of every cumulant `κ_n`, `n ≥ 2`, on the whole logarithmic line. -/
theorem integrable_kap (hk : 0 < k) (hc : ∀ i, 0 < c i) {t b : Fin k} (ht : ∀ i ≠ t, s i < s t)
    (hb : ∀ i ≠ b, s b < s i) {n : ℕ} (hn : 2 ≤ n) : Integrable (kap c s n) := by
  have hO : IntegrableOn (kap c s n) (Set.Ioi 0) := by
    refine Integrable.mono' ((Tmaj_top (c := c) ht).2.const_mul (Cb (Gs s t) n))
      (continuous_kap hk hc n).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]
    exact (abs_kap_le hk hc t hn x).trans
      (mul_le_mul_of_nonneg_left (tail_le_Tmaj hk hc t x) (Cb_nonneg (Gs_nonneg s t) n))
  have hI : IntegrableOn (kap c s n) (Set.Iic 0) := by
    refine Integrable.mono' ((Tmaj_bot (c := c) hb).2.const_mul (Cb (Gs s b) n))
      (continuous_kap hk hc n).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs]
    exact (abs_kap_le hk hc b hn x).trans
      (mul_le_mul_of_nonneg_left (tail_le_Tmaj hk hc b x) (Cb_nonneg (Gs_nonneg s b) n))
  have := hI.union hO
  rw [Set.Iic_union_Ioi] at this
  exact integrableOn_univ.mp this

theorem strict_of_max (hs : Function.Injective s) {t : Fin k} (ht : ∀ i, s i ≤ s t) :
    ∀ i ≠ t, s i < s t := fun i hi => lt_of_le_of_ne (ht i) fun h => hi (hs h)

theorem strict_of_min (hs : Function.Injective s) {b : Fin k} (hb : ∀ i, s b ≤ s i) :
    ∀ i ≠ b, s b < s i := fun i hi => lt_of_le_of_ne (hb i) fun h => hi (hs h).symm

/-- **Thm VI.9 (EXACT, global Fisher-information and cumulant sum rules).** For a positive
finite mixture with distinct weights, maximal weight `s₊ = s_t` and minimal weight `s₋ = s_b`:
every `κ_n`, `n ≥ 2`, is absolutely integrable on `ℝ`, `∫ I_x dx = ∫ κ₂ dx = s₊ − s₋`
(with `I_x = Σ π_i (D ln π_i)² = κ₂`, `fisher_info_eq`), and `∫ κ_n dx = 0` for `n ≥ 3`. -/
theorem fisher_sum_rules (hk : 0 < k) (hc : ∀ i, 0 < c i) (hs : Function.Injective s)
    {t b : Fin k} (ht : ∀ i, s i ≤ s t) (hb : ∀ i, s b ≤ s i) :
    (∀ n, 2 ≤ n → Integrable (kap c s n)) ∧
    ∫ x, kap c s 2 x = s t - s b ∧
    ∀ n, 3 ≤ n → ∫ x, kap c s n x = 0 := by
  have ht' := strict_of_max hs ht
  have hb' := strict_of_min hs hb
  refine ⟨fun n hn => integrable_kap hk hc ht' hb' hn, ?_, fun n hn => ?_⟩
  · exact integral_of_hasDerivAt_of_tendsto (fun x => hasDerivAt_kap hk hc 1 x)
      (integrable_kap hk hc ht' hb' le_rfl) (tendsto_kap1_atBot hk hc hb')
      (tendsto_kap1_atTop hk hc ht')
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [integral_of_hasDerivAt_of_tendsto (fun x => hasDerivAt_kap hk hc m x)
      (integrable_kap hk hc ht' hb' (by omega)) (tendsto_kap_atBot hk hc hb' (by omega))
      (tendsto_kap_atTop hk hc ht' (by omega)), sub_self]

end SumRules

section FisherRigidity
open Filter Topology MeasureTheory
variable {k : ℕ} {c s : Fin k → ℝ}

theorem hasDerivAt_arcsin' {y : ℝ} (h1 : -1 < y) (h2 : y < 1) :
    HasDerivAt Real.arcsin (Real.sqrt (1 - y ^ 2))⁻¹ y := by
  have hpos : 0 < Real.sqrt (1 - y ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have h := HasDerivAt.of_local_left_inverse (f := Real.sin) Real.continuous_arcsin.continuousAt
    (Real.hasDerivAt_sin (Real.arcsin y)) (by rw [Real.cos_arcsin]; exact hpos.ne')
    (Filter.eventually_of_mem (Ioo_mem_nhds h1 h2) fun z hz => Real.sin_arcsin hz.1.le hz.2.le)
  rwa [Real.cos_arcsin] at h

theorem sqrt_sum_le {ι : Type*} (S : Finset ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    Real.sqrt (∑ i ∈ S, f i) ≤ ∑ i ∈ S, Real.sqrt (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [sum_insert ha, sum_insert ha]
    have hS : 0 ≤ ∑ i ∈ S, f i := sum_nonneg fun i _ => hf i
    have h2 : 0 ≤ ∑ i ∈ S, Real.sqrt (f i) := sum_nonneg fun i _ => Real.sqrt_nonneg _
    calc Real.sqrt (f a + ∑ i ∈ S, f i) ≤ Real.sqrt (f a) + Real.sqrt (∑ i ∈ S, f i) := by
          rw [Real.sqrt_le_left (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
          nlinarith [Real.sq_sqrt (hf a), Real.sq_sqrt hS, Real.sqrt_nonneg (f a),
            Real.sqrt_nonneg (∑ i ∈ S, f i)]
      _ ≤ _ := by linarith [ih]

/-- Square-root exponential majorant. -/
noncomputable def Smaj (c s : Fin k → ℝ) (t : Fin k) (x : ℝ) : ℝ :=
  ∑ i ∈ univ.erase t, Real.sqrt (c i / c t) * Real.exp ((s i - s t) / 2 * x)

theorem sqrt_Tmaj_le (hc : ∀ i, 0 < c i) (t : Fin k) (x : ℝ) :
    Real.sqrt (Tmaj c s t x) ≤ Smaj c s t x := by
  refine (sqrt_sum_le _ _ fun i => (mul_pos (div_pos (hc i) (hc t)) (Real.exp_pos _)).le).trans
    (le_of_eq (sum_congr rfl fun i _ => ?_))
  rw [Real.sqrt_mul (div_pos (hc i) (hc t)).le]
  congr 1
  rw [show Real.exp ((s i - s t) * x) = Real.exp ((s i - s t) / 2 * x) ^ 2 by
    rw [← Real.exp_nat_mul]; ring_nf]
  exact Real.sqrt_sq (Real.exp_pos _).le

theorem Smaj_top {t : Fin k} (ht : ∀ i ≠ t, s i < s t) : IntegrableOn (Smaj c s t) (Set.Ioi 0) := by
  unfold Smaj
  refine integrable_finsetSum _ fun i hi => ?_
  exact (integrableOn_exp_mul_Ioi (by linarith [ht i (ne_of_mem_erase hi)] : (s i - s t) / 2 < 0)
    0).const_mul _

theorem Smaj_bot {t : Fin k} (hb : ∀ i ≠ t, s t < s i) : IntegrableOn (Smaj c s t) (Set.Iic 0) := by
  unfold Smaj
  refine integrable_finsetSum _ fun i hi => ?_
  exact (integrableOn_exp_mul_Iic (by linarith [hb i (ne_of_mem_erase hi)] : 0 < (s i - s t) / 2)
    0).const_mul _

/-- `√κ₂` (the Fisher speed) is integrable on the whole line. -/
theorem integrable_sqrt_kap2 (hk : 0 < k) (hc : ∀ i, 0 < c i) {t b : Fin k}
    (ht : ∀ i ≠ t, s i < s t) (hb : ∀ i ≠ b, s b < s i) :
    Integrable (fun x => Real.sqrt (kap c s 2 x)) := by
  have hcont : Continuous (fun x => Real.sqrt (kap c s 2 x)) :=
    Real.continuous_sqrt.comp (continuous_kap hk hc 2)
  have key : ∀ u : Fin k, ∀ x, ‖Real.sqrt (kap c s 2 x)‖ ≤
      Real.sqrt (Cb (Gs s u) 2) * Smaj c s u x := by
    intro u x
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have h1 : kap c s 2 x ≤ Cb (Gs s u) 2 * Tmaj c s u x :=
      (le_abs_self _).trans ((abs_kap_le hk hc u le_rfl x).trans
        (mul_le_mul_of_nonneg_left (tail_le_Tmaj hk hc u x) (Cb_nonneg (Gs_nonneg s u) 2)))
    calc Real.sqrt (kap c s 2 x) ≤ Real.sqrt (Cb (Gs s u) 2 * Tmaj c s u x) := Real.sqrt_le_sqrt h1
      _ = Real.sqrt (Cb (Gs s u) 2) * Real.sqrt (Tmaj c s u x) :=
          Real.sqrt_mul (Cb_nonneg (Gs_nonneg s u) 2) _
      _ ≤ _ := mul_le_mul_of_nonneg_left (sqrt_Tmaj_le hc u x) (Real.sqrt_nonneg _)
  have hO : IntegrableOn (fun x => Real.sqrt (kap c s 2 x)) (Set.Ioi 0) :=
    Integrable.mono' ((Smaj_top (c := c) ht).const_mul _) hcont.aestronglyMeasurable
      (ae_of_all _ (key t))
  have hI : IntegrableOn (fun x => Real.sqrt (kap c s 2 x)) (Set.Iic 0) :=
    Integrable.mono' ((Smaj_bot (c := c) hb).const_mul _) hcont.aestronglyMeasurable
      (ae_of_all _ (key b))
  have := hI.union hO
  rw [Set.Iic_union_Ioi] at this
  exact integrableOn_univ.mp this

/-- **Exact Bhatia–Davis slack**: `(M − κ₁)(κ₁ − m) − κ₂ = Σ_i π_i (M − s_i)(s_i − m)`. -/
theorem bd_slack (hk : 0 < k) (hc : ∀ i, 0 < c i) (M m x : ℝ) :
    (M - kap c s 1 x) * (kap c s 1 x - m) - kap c s 2 x
      = ∑ i, frac c s i x * (M - s i) * (s i - m) := by
  rw [kap_two hk hc, kap_one hk hc, mom_eq, mom_eq]
  have h1 := sum_frac (s := s) hk hc x
  rw [show ∑ i, frac c s i x * (M - s i) * (s i - m)
      = -(∑ i, s i ^ 2 * frac c s i x) + (M + m) * (∑ i, s i ^ 1 * frac c s i x)
        - M * m * ∑ i, frac c s i x by
    simp only [mul_sum, ← sum_neg_distrib, ← sum_add_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by ring, h1]
  ring

/-- **Thm VI.12 (EXACT, Fisher-length rigidity).** Let a positive finite mixture have distinct
weights, `k ≥ 2`, extreme weights `m = s_b < M = s_t`. Then the Fisher length
`L_F = ∫ √(I_x) dx = ∫ √κ₂ dx` (absolutely convergent) satisfies `L_F ≥ π`, with equality iff
every active weight is one of the two endpoints; moreover the excess is exactly
`L_F − π = ∫ (√κ₂ − κ₂/√((M−κ₁)(κ₁−m))) dx` (the paper's Bhatia–Davis-slack integral, written in
the variable `x` instead of `μ = κ₁`). -/
theorem fisher_length_rigidity (hk : 2 ≤ k) (hc : ∀ i, 0 < c i) (hs : Function.Injective s)
    {t b : Fin k} (ht : ∀ i, s i ≤ s t) (hb : ∀ i, s b ≤ s i) :
    Integrable (fun x => Real.sqrt (kap c s 2 x)) ∧
    Real.pi ≤ ∫ x, Real.sqrt (kap c s 2 x) ∧
    ((∫ x, Real.sqrt (kap c s 2 x)) = Real.pi ↔ ∀ i, s i = s b ∨ s i = s t) ∧
    (∫ x, Real.sqrt (kap c s 2 x)) - Real.pi =
      ∫ x, (Real.sqrt (kap c s 2 x) - kap c s 2 x /
        Real.sqrt ((s t - kap c s 1 x) * (kap c s 1 x - s b))) := by
  have hk0 : 0 < k := by omega
  have ht' := strict_of_max hs ht
  have hb' := strict_of_min hs hb
  have htb : t ≠ b := by
    intro h
    have hall : ∀ i, i = t := fun i => hs (le_antisymm (ht i) (by rw [h]; exact hb i))
    have := (hall ⟨0, by omega⟩).trans (hall ⟨1, by omega⟩).symm
    simp [Fin.ext_iff] at this
  have hMm : s b < s t := hb' t htb
  set M := s t
  set m := s b
  set f : ℝ → ℝ := fun x => Real.sqrt (kap c s 2 x)
  set B : ℝ → ℝ := fun x => (M - kap c s 1 x) * (kap c s 1 x - m)
  set g : ℝ → ℝ := fun x => kap c s 2 x / Real.sqrt (B x)
  -- the mean lies strictly inside `(m, M)`
  have hlo : ∀ x, m < kap c s 1 x := by
    intro x
    have e : kap c s 1 x - m = ∑ i, frac c s i x * (s i - m) := by
      rw [kap_one hk0 hc, mom_eq]
      simp only [pow_one, mul_sub, sum_sub_distrib, ← sum_mul, sum_frac (s := s) hk0 hc x]
      rw [one_mul]; exact congrArg₂ _ (sum_congr rfl fun i _ => mul_comm _ _) rfl
    have : frac c s t x * (s t - m) ≤ ∑ i, frac c s i x * (s i - m) :=
      single_le_sum (f := fun i => frac c s i x * (s i - m))
        (fun i _ => mul_nonneg (frac_pos hk0 hc i x).le (by linarith [hb i])) (mem_univ t)
    have := mul_pos (frac_pos (s := s) hk0 hc t x) (sub_pos.mpr hMm)
    linarith
  have hhi : ∀ x, kap c s 1 x < M := by
    intro x
    have e : M - kap c s 1 x = ∑ i, frac c s i x * (M - s i) := by
      rw [kap_one hk0 hc, mom_eq]
      simp only [pow_one, mul_sub, sum_sub_distrib]
      rw [← sum_mul, sum_frac (s := s) hk0 hc x, one_mul]
      exact congrArg (M - ·) (sum_congr rfl fun i _ => mul_comm _ _)
    have : frac c s b x * (M - s b) ≤ ∑ i, frac c s i x * (M - s i) :=
      single_le_sum (f := fun i => frac c s i x * (M - s i))
        (fun i _ => mul_nonneg (frac_pos hk0 hc i x).le (by linarith [ht i])) (mem_univ b)
    have := mul_pos (frac_pos (s := s) hk0 hc b x) (sub_pos.mpr hMm)
    linarith
  have hBpos : ∀ x, 0 < B x := fun x => mul_pos (sub_pos.mpr (hhi x)) (sub_pos.mpr (hlo x))
  have hVpos : ∀ x, 0 < kap c s 2 x := by
    intro x
    rw [← (fisher_info_eq hk0 hc x).2]
    have : frac c s t x * (s t - kap c s 1 x) ^ 2 ≤ ∑ i, frac c s i x * (s i - kap c s 1 x) ^ 2 :=
      single_le_sum (f := fun i => frac c s i x * (s i - kap c s 1 x) ^ 2)
        (fun i _ => mul_nonneg (frac_pos hk0 hc i x).le (sq_nonneg _)) (mem_univ t)
    have := mul_pos (frac_pos (s := s) hk0 hc t x) (pow_pos (sub_pos.mpr (hhi x)) 2)
    linarith
  have hslack : ∀ x, B x - kap c s 2 x = ∑ i, frac c s i x * (M - s i) * (s i - m) :=
    fun x => bd_slack hk0 hc M m x
  have hVB : ∀ x, kap c s 2 x ≤ B x := by
    intro x
    have : 0 ≤ ∑ i, frac c s i x * (M - s i) * (s i - m) := sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (frac_pos hk0 hc i x).le (by linarith [ht i])) (by linarith [hb i])
    linarith [hslack x]
  have hgf : ∀ x, g x ≤ f x := by
    intro x
    have hV := hVpos x
    calc g x ≤ kap c s 2 x / Real.sqrt (kap c s 2 x) :=
          div_le_div_of_nonneg_left hV.le (Real.sqrt_pos.mpr hV) (Real.sqrt_le_sqrt (hVB x))
      _ = f x := Real.div_sqrt
  have hg0 : ∀ x, 0 ≤ g x := fun x => div_nonneg (hVpos x).le (Real.sqrt_nonneg _)
  -- antiderivative of `g`
  set Φ : ℝ → ℝ := fun x => Real.arcsin ((2 * kap c s 1 x - M - m) / (M - m))
  have hΦ : ∀ x, HasDerivAt Φ (g x) x := by
    intro x
    have hMm' : 0 < M - m := sub_pos.mpr hMm
    have hu : HasDerivAt (fun y => (2 * kap c s 1 y - M - m) / (M - m))
        (2 * kap c s 2 x / (M - m)) x :=
      ((((hasDerivAt_kap hk0 hc 1 x).const_mul 2).sub_const M).sub_const m).div_const _
    have hy1 : -1 < (2 * kap c s 1 x - M - m) / (M - m) := by
      rw [lt_div_iff₀ hMm']; linarith [hlo x]
    have hy2 : (2 * kap c s 1 x - M - m) / (M - m) < 1 := by
      rw [div_lt_iff₀ hMm']; linarith [hhi x]
    have h0 := (hasDerivAt_arcsin' hy1 hy2).comp x hu
    have h : HasDerivAt Φ _ x := h0
    convert h using 1
    have hsq : 1 - ((2 * kap c s 1 x - M - m) / (M - m)) ^ 2 = (2 * Real.sqrt (B x) / (M - m)) ^ 2 := by
      simp only [div_pow, mul_pow]
      rw [Real.sq_sqrt (hBpos x).le]
      field_simp; simp only [B]; ring
    rw [hsq, Real.sqrt_sq (div_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) hMm'.le)]
    have := Real.sqrt_pos.mpr (hBpos x)
    simp only [g]
    field_simp
  have hf_int : Integrable f := integrable_sqrt_kap2 hk0 hc ht' hb'
  have hg_cont : Continuous g :=
    (continuous_kap hk0 hc 2).div (Real.continuous_sqrt.comp (((continuous_const.sub
      (continuous_kap hk0 hc 1)).mul ((continuous_kap hk0 hc 1).sub continuous_const))))
      (fun x => (Real.sqrt_pos.mpr (hBpos x)).ne')
  have hg_int : Integrable g := Integrable.mono' hf_int hg_cont.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (hg0 x)]; exact hgf x)
  have hlim : ∀ (l : Filter ℝ) (μ0 : ℝ), Tendsto (kap c s 1) l (𝓝 μ0) →
      Tendsto Φ l (𝓝 (Real.arcsin ((2 * μ0 - M - m) / (M - m)))) := by
    intro l μ0 h
    exact (Real.continuous_arcsin.tendsto _).comp
      ((((h.const_mul 2).sub_const M).sub_const m).div_const _)
  have hΦtop := hlim atTop M (tendsto_kap1_atTop hk0 hc ht')
  have hΦbot := hlim atBot m (tendsto_kap1_atBot hk0 hc hb')
  have hne : M - m ≠ 0 := (sub_pos.mpr hMm).ne'
  rw [show (2 * M - M - m) / (M - m) = 1 by field_simp; ring, Real.arcsin_one] at hΦtop
  rw [show (2 * m - M - m) / (M - m) = -1 by field_simp; ring, Real.arcsin_neg_one] at hΦbot
  have hgπ : ∫ x, g x = Real.pi := by
    rw [integral_of_hasDerivAt_of_tendsto hΦ hg_int hΦbot hΦtop]; ring
  have hexcess : (∫ x, f x) - Real.pi = ∫ x, (f x - g x) := by
    rw [integral_sub hf_int hg_int, hgπ]
  refine ⟨hf_int, ?_, ⟨fun heq => ?_, fun hend => ?_⟩, hexcess⟩
  · rw [← hgπ]; exact integral_mono hg_int hf_int hgf
  · by_contra hcon
    simp only [not_forall, not_or] at hcon
    obtain ⟨i, hib, hit⟩ := hcon
    have hi1 : m < s i := lt_of_le_of_ne (hb i) (fun h => hib h.symm)
    have hi2 : s i < M := lt_of_le_of_ne (ht i) hit
    have hlt : ∀ x, g x < f x := by
      intro x
      have hV := hVpos x
      have hsl : 0 < B x - kap c s 2 x := by
        rw [hslack x]
        have : frac c s i x * (M - s i) * (s i - m) ≤ ∑ j, frac c s j x * (M - s j) * (s j - m) :=
          single_le_sum (f := fun j => frac c s j x * (M - s j) * (s j - m))
            (fun j _ => mul_nonneg (mul_nonneg (frac_pos hk0 hc j x).le (by linarith [ht j]))
              (by linarith [hb j])) (mem_univ i)
        have := mul_pos (mul_pos (frac_pos (s := s) hk0 hc i x) (sub_pos.mpr hi2)) (sub_pos.mpr hi1)
        linarith
      calc g x < kap c s 2 x / Real.sqrt (kap c s 2 x) :=
            div_lt_div_of_pos_left hV (Real.sqrt_pos.mpr hV)
              (Real.sqrt_lt_sqrt hV.le (by linarith))
        _ = f x := Real.div_sqrt
    have hpos : 0 < ∫ x, (f x - g x) := by
      rw [integral_pos_iff_support_of_nonneg (fun x => sub_nonneg.mpr (hgf x)) (hf_int.sub hg_int)]
      have : Function.support (fun x => f x - g x) = Set.univ :=
        Set.eq_univ_of_forall fun x => (sub_pos.mpr (hlt x)).ne'
      rw [this]; simp
    rw [← hexcess, heq, sub_self] at hpos
    exact lt_irrefl _ hpos
  · have hfg : ∀ x, f x = g x := by
      intro x
      have hV := hVpos x
      have : B x = kap c s 2 x := by
        have h0 : ∑ i, frac c s i x * (M - s i) * (s i - m) = 0 := sum_eq_zero fun i _ => by
          rcases hend i with h | h
          · simp only [m] at h ⊢; rw [h]; ring
          · simp only [M] at h ⊢; rw [h]; ring
        linarith [hslack x]
      simp only [f, g]; rw [this, Real.div_sqrt]
    rw [← hgπ]; exact integral_congr_ae (ae_of_all _ hfg)

end FisherRigidity

end APEX.Archive.W075

