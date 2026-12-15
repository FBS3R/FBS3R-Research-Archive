import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.MvPolynomial
import APEX.S3.Sphere

/-!
# Orthogonality of spherical harmonics of different degrees in `L²(S³)`

The round surface measure on `S³` is Mathlib's `(volume : Measure (EuclideanSpace ℝ (Fin 4))).toSphere`.

* `G p = ∫_{ℝ⁴} p(x) e^{-|x|²} dx` (Gaussian functional); `integrable_poly_gauss`.
* `G_pderiv`: `G(∂ᵢ p) = 2 G(xᵢ p)` (integration by parts, Mathlib's line-derivative version).
* `G_harm_mul`: for `h ∈ H_k` and `q` homogeneous of degree `l < k`, `G(h q) = 0`
  (Euler identity + integration by parts + induction on `k`).
* `G_eq_sphere`: for `f ∈ P_d`, `G f = c_d · ∫_{S³} f dσ` with `c_d = ∫₀^∞ r^{d+3} e^{-r²} dr > 0`
  (polar coordinates, `measurePreserving_homeomorphUnitSphereProd`).
* **`sphere_orthogonal`**: `∫_{S³} h q dσ = 0` for `h ∈ H_k`, `q ∈ H_l`, `k ≠ l`.
-/

open MeasureTheory MvPolynomial Real Set Metric
open APEX.S3.Sphere

namespace APEX.S3.Orth

/-- `ℝ⁴` with the Euclidean norm. -/
abbrev V4 := EuclideanSpace ℝ (Fin 4)

/-- Polynomial function on `ℝ⁴`. -/
noncomputable def ev (p : MvPolynomial (Fin 4) ℝ) (x : V4) : ℝ := eval (fun i => x i) p

/-- The Gaussian weight `e^{-|x|²}`. -/
noncomputable def gs (x : V4) : ℝ := rexp (-(‖x‖ ^ 2))

/-- The Gaussian functional. -/
noncomputable def G (p : MvPolynomial (Fin 4) ℝ) : ℝ := ∫ x, ev p x * gs x

lemma ev_add (p q : MvPolynomial (Fin 4) ℝ) (x : V4) : ev (p + q) x = ev p x + ev q x := by
  simp [ev]

lemma ev_mul (p q : MvPolynomial (Fin 4) ℝ) (x : V4) : ev (p * q) x = ev p x * ev q x := by
  simp [ev]

lemma ev_C (a : ℝ) (x : V4) : ev (C a) x = a := by simp [ev]

lemma ev_X (i : Fin 4) (x : V4) : ev (X i) x = x i := by simp [ev]

lemma continuous_ev (p : MvPolynomial (Fin 4) ℝ) : Continuous (ev p) := by
  unfold ev
  exact (MvPolynomial.continuous_eval p).comp (by fun_prop)

lemma continuous_gs : Continuous gs := by unfold gs; fun_prop

lemma gs_pos (x : V4) : 0 < gs x := Real.exp_pos _

/-! ### integrability -/

lemma coord_le (x : V4) (i : Fin 4) : |x i| ≤ 1 + ‖x‖ ^ 2 := by
  have h := PiLp.norm_apply_le x i
  rw [Real.norm_eq_abs] at h
  nlinarith [sq_nonneg (‖x‖ - 1), norm_nonneg x]

lemma ev_bound (p : MvPolynomial (Fin 4) ℝ) :
    ∃ C N, 0 ≤ C ∧ ∀ x : V4, |ev p x| ≤ C * (1 + ‖x‖ ^ 2) ^ N := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨|a|, 0, abs_nonneg a, fun x => by simp [ev_C]⟩
  | add p q hp hq =>
    obtain ⟨C1, N1, hC1, h1⟩ := hp
    obtain ⟨C2, N2, hC2, h2⟩ := hq
    refine ⟨C1 + C2, N1 + N2, add_nonneg hC1 hC2, fun x => ?_⟩
    have hb : 1 ≤ 1 + ‖x‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    have e1 : (1 + ‖x‖ ^ 2) ^ N1 ≤ (1 + ‖x‖ ^ 2) ^ (N1 + N2) := pow_le_pow_right₀ hb (by omega)
    have e2 : (1 + ‖x‖ ^ 2) ^ N2 ≤ (1 + ‖x‖ ^ 2) ^ (N1 + N2) := pow_le_pow_right₀ hb (by omega)
    rw [ev_add]
    calc |ev p x + ev q x| ≤ |ev p x| + |ev q x| := abs_add_le _ _
      _ ≤ C1 * (1 + ‖x‖ ^ 2) ^ N1 + C2 * (1 + ‖x‖ ^ 2) ^ N2 := add_le_add (h1 x) (h2 x)
      _ ≤ (C1 + C2) * (1 + ‖x‖ ^ 2) ^ (N1 + N2) := by
        nlinarith [mul_le_mul_of_nonneg_left e1 hC1, mul_le_mul_of_nonneg_left e2 hC2]
  | mul_X p i hp =>
    obtain ⟨C, N, hC, h⟩ := hp
    refine ⟨C, N + 1, hC, fun x => ?_⟩
    rw [ev_mul, ev_X, abs_mul, pow_succ, ← mul_assoc]
    exact mul_le_mul (h x) (coord_le x i) (abs_nonneg _)
      (mul_nonneg hC (pow_nonneg (by positivity) _))

lemma poly_exp_bound (N : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    (1 + t) ^ N * rexp (-t) ≤ (2 * N + 2 : ℝ) ^ N * rexp (-(t / 2)) := by
  set M : ℝ := 2 * N + 2 with hM
  have hMpos : 0 < M := by positivity
  have h1 : 1 + t ≤ M * rexp (t / M) := by
    have := Real.add_one_le_exp (t / M)
    have hM1 : 1 ≤ M := by rw [hM]; have : (0 : ℝ) ≤ N := Nat.cast_nonneg N; linarith
    calc 1 + t ≤ M * (t / M + 1) := by
          rw [mul_add, mul_div_cancel₀ t hMpos.ne', mul_one]; linarith
      _ ≤ M * rexp (t / M) := mul_le_mul_of_nonneg_left (by linarith) hMpos.le
  have h2 : (1 + t) ^ N ≤ M ^ N * rexp (N * (t / M)) := by
    calc (1 + t) ^ N ≤ (M * rexp (t / M)) ^ N := pow_le_pow_left₀ (by linarith) h1 N
      _ = M ^ N * rexp (N * (t / M)) := by rw [mul_pow, ← Real.exp_nat_mul]
  have h3 : rexp (N * (t / M)) ≤ rexp (t / 2) := by
    apply Real.exp_le_exp.mpr
    rw [mul_div_assoc']
    rw [div_le_div_iff₀ hMpos (by norm_num : (0 : ℝ) < 2)]
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith
  calc (1 + t) ^ N * rexp (-t) ≤ M ^ N * rexp (t / 2) * rexp (-t) :=
        mul_le_mul_of_nonneg_right (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity)))
          (Real.exp_pos _).le
    _ = M ^ N * rexp (-(t / 2)) := by rw [mul_assoc, ← Real.exp_add]; ring_nf

lemma integrable_gs_half : Integrable (fun x : V4 => rexp (-(‖x‖ ^ 2 / 2))) := by
  have key := (integrable_fun_norm_addHaar (volume : Measure V4)
    (f := fun y : ℝ => rexp (-(y ^ 2 / 2)))).mpr ?_
  · exact key
  · have hdim : Module.finrank ℝ V4 = 4 := finrank_euclideanSpace_fin
    rw [hdim]
    have h := integrableOn_rpow_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num) (s := 3) (by norm_num)
    refine h.congr_fun (fun y hy => ?_) measurableSet_Ioi
    simp only [smul_eq_mul]
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    congr 2; ring

theorem integrable_poly_gauss (p : MvPolynomial (Fin 4) ℝ) :
    Integrable (fun x => ev p x * gs x) := by
  obtain ⟨C, N, hC, h⟩ := ev_bound p
  refine Integrable.mono' ((integrable_gs_half).const_mul (C * (2 * N + 2 : ℝ) ^ N))
    ((continuous_ev p).mul continuous_gs).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gs_pos x)]
  have hb := poly_exp_bound N (‖x‖ ^ 2) (sq_nonneg _)
  calc |ev p x| * gs x ≤ C * (1 + ‖x‖ ^ 2) ^ N * gs x :=
        mul_le_mul_of_nonneg_right (h x) (gs_pos x).le
    _ = C * ((1 + ‖x‖ ^ 2) ^ N * rexp (-(‖x‖ ^ 2))) := by rw [gs]; ring
    _ ≤ C * ((2 * N + 2 : ℝ) ^ N * rexp (-(‖x‖ ^ 2 / 2))) := mul_le_mul_of_nonneg_left hb hC
    _ = _ := by ring

/-! ### linearity of `G` -/

lemma G_add (p q : MvPolynomial (Fin 4) ℝ) : G (p + q) = G p + G q := by
  unfold G
  simp_rw [ev_add, add_mul]
  exact integral_add (integrable_poly_gauss p) (integrable_poly_gauss q)

lemma G_C_mul (a : ℝ) (p : MvPolynomial (Fin 4) ℝ) : G (C a * p) = a * G p := by
  unfold G
  simp_rw [ev_mul, ev_C, mul_assoc]
  exact integral_const_mul a _

lemma G_zero : G 0 = 0 := by simp [G, ev]

lemma G_sum (s : Finset (Fin 4)) (f : Fin 4 → MvPolynomial (Fin 4) ℝ) :
    G (∑ i ∈ s, f i) = ∑ i ∈ s, G (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [G_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, G_add, ih]

/-! ### integration by parts -/

lemma line_point (x : V4) (i : Fin 4) (t : ℝ) :
    (fun j => (x + t • EuclideanSpace.single i (1 : ℝ)) j)
      = Function.update (fun j => x j) i (x i + t) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj, Function.update_of_ne hj]

lemma hasLineDerivAt_ev (p : MvPolynomial (Fin 4) ℝ) (x : V4) (i : Fin 4) :
    HasLineDerivAt ℝ (ev p) (ev (pderiv i p) x) x (EuclideanSpace.single i (1 : ℝ)) := by
  unfold HasLineDerivAt
  have h := (hasDerivAt_eval_update p (fun j => x j) i (x i + 0)).comp (0 : ℝ)
    ((hasDerivAt_id (0 : ℝ)).const_add (x i))
  simp only [add_zero, mul_one, Function.update_eq_self] at h
  convert h using 1
  · funext t
    simp only [ev, Function.comp]
    rw [line_point]
  · rfl

lemma norm_line_sq (x : V4) (i : Fin 4) (t : ℝ) :
    ‖x + t • EuclideanSpace.single i (1 : ℝ)‖ ^ 2 = ‖x‖ ^ 2 + 2 * t * x i + t ^ 2 := by
  have he : ‖EuclideanSpace.single i (1 : ℝ)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_right]; simp
  rw [@norm_add_sq_real, real_inner_smul_right, EuclideanSpace.inner_single_right, norm_smul,
    mul_pow, he, Real.norm_eq_abs, sq_abs]
  simp
  ring

lemma hasLineDerivAt_gs (x : V4) (i : Fin 4) :
    HasLineDerivAt ℝ gs (-2 * x i * gs x) x (EuclideanSpace.single i (1 : ℝ)) := by
  unfold HasLineDerivAt gs
  have e : (fun t : ℝ => rexp (-(‖x + t • EuclideanSpace.single i (1 : ℝ)‖ ^ 2)))
      = fun t => rexp (-(‖x‖ ^ 2 + 2 * t * x i + t ^ 2)) := by
    funext t; rw [norm_line_sq]
  rw [e]
  have hpoly : HasDerivAt (fun t : ℝ => -(‖x‖ ^ 2 + 2 * t * x i + t ^ 2)) (-(2 * x i)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => ‖x‖ ^ 2 + 2 * t * x i + t ^ 2) (2 * x i) 0 := by
      have a := ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (x i)
      have b := (hasDerivAt_pow 2 (0 : ℝ))
      have c := ((a.const_add (‖x‖ ^ 2)).add b)
      convert c using 1
      · funext t; simp [id]
      · simp
    exact h1.neg
  have := hpoly.exp
  convert this using 1
  simp; ring

theorem G_pderiv (p : MvPolynomial (Fin 4) ℝ) (i : Fin 4) :
    G (pderiv i p) = 2 * G (X i * p) := by
  have hibp := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (μ := (volume : Measure V4)) (B := ContinuousLinearMap.mul ℝ ℝ)
    (f := ev p) (f' := ev (pderiv i p)) (g := gs) (g' := fun x => -2 * x i * gs x)
    (v := EuclideanSpace.single i (1 : ℝ))
    (by simpa using integrable_poly_gauss (pderiv i p))
    (by
      have := (integrable_poly_gauss (X i * p)).const_mul (-2)
      refine this.congr (ae_of_all _ fun x => ?_)
      simp only [ContinuousLinearMap.mul_apply', ev_mul, ev_X]; ring)
    (by simpa using integrable_poly_gauss p)
    (fun x _ => hasLineDerivAt_ev p x i) (fun x _ => hasLineDerivAt_gs x i)
  simp only [ContinuousLinearMap.mul_apply'] at hibp
  have e1 : ∫ x, ev p x * (-2 * x i * gs x) = -2 * G (X i * p) := by
    unfold G
    rw [← integral_const_mul]
    congr 1; funext x; rw [ev_mul, ev_X]; ring
  unfold G at e1 ⊢
  linarith

/-! ### the algebraic orthogonality -/

lemma pderiv_of_PP_zero {q : MvPolynomial (Fin 4) ℝ} (hq : q ∈ PP ℝ 0) (i : Fin 4) :
    pderiv i q = 0 := by
  by_cases h0 : q = 0
  · simp [h0]
  · have hdeg : q.totalDegree = 0 := (show q.IsHomogeneous 0 from hq).totalDegree h0
    rw [totalDegree_eq_zero_iff_eq_C.mp hdeg, pderiv_C]

lemma pderiv_mem_HH {h : MvPolynomial (Fin 4) ℝ} {k : ℕ} (hh : h ∈ HH ℝ (k + 1)) (i : Fin 4) :
    pderiv i h ∈ HH ℝ k := by
  obtain ⟨hP, hΔ⟩ := hh
  refine ⟨?_, ?_⟩
  · have := isHomogeneous_pderiv' (i := i) (show h.IsHomogeneous (k + 1) from hP)
    simpa using this
  · have hΔ' : lap h = 0 := hΔ
    show lapL ℝ (pderiv i h) = 0
    change lap (pderiv i h) = 0
    unfold lap at hΔ' ⊢
    have : ∑ j, pderiv j (pderiv j (pderiv i h)) = pderiv i (∑ j, pderiv j (pderiv j h)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pderiv_comm j i, pderiv_comm j i]
    rw [this, hΔ', map_zero]

lemma pderiv_mem_PP {q : MvPolynomial (Fin 4) ℝ} {l : ℕ} (hq : q ∈ PP ℝ (l + 1)) (i : Fin 4) :
    pderiv i q ∈ PP ℝ l := by
  have := isHomogeneous_pderiv' (i := i) (show q.IsHomogeneous (l + 1) from hq)
  simpa using this

theorem G_harm_mul : ∀ (k : ℕ) {h : MvPolynomial (Fin 4) ℝ}, h ∈ HH ℝ k →
    ∀ {l : ℕ}, l < k → ∀ {q : MvPolynomial (Fin 4) ℝ}, q ∈ PP ℝ l → G (h * q) = 0
  | 0, _, _, l, hl, _, _ => absurd hl (Nat.not_lt_zero l)
  | k + 1, h, hh, l, hl, q, hq => by
    have hE := euler_of_isHomogeneous (show h.IsHomogeneous (k + 1) from hh.1)
    have hΔ : lap h = 0 := hh.2
    -- (k+1) G(hq) = G(E h · q) = Σ G(xᵢ ∂ᵢh q) = ½ Σ G(∂ᵢ(∂ᵢh q))
    have step1 : ((k + 1 : ℕ) : ℝ) * G (h * q) = G (euler h * q) := by
      rw [hE, ← G_C_mul]; congr 1; simp [mul_assoc]
    have step2 : G (euler h * q) = ∑ i, G (X i * (pderiv i h * q)) := by
      rw [euler, Finset.sum_mul, G_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc]
    have step3 : ∀ i, 2 * G (X i * (pderiv i h * q))
        = G (pderiv i (pderiv i h) * q) + G (pderiv i h * pderiv i q) := by
      intro i
      rw [← G_pderiv, Derivation.leibniz, smul_eq_mul, smul_eq_mul, G_add]
      ring_nf
    have hlap : ∑ i, G (pderiv i (pderiv i h) * q) = 0 := by
      rw [← G_sum, ← Finset.sum_mul]
      have : ∑ i, pderiv i (pderiv i h) = lap h := rfl
      rw [this, hΔ, zero_mul, G_zero]
    have hrest : ∀ i, G (pderiv i h * pderiv i q) = 0 := by
      intro i
      cases l with
      | zero => rw [pderiv_of_PP_zero hq i, mul_zero, G_zero]
      | succ l =>
        exact G_harm_mul k (pderiv_mem_HH hh i) (by omega) (pderiv_mem_PP hq i)
    have total : 2 * (((k + 1 : ℕ) : ℝ) * G (h * q)) = 0 := by
      rw [step1, step2, Finset.mul_sum]
      simp_rw [step3, hrest, add_zero]
      exact hlap
    have hk : (2 : ℝ) * ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have : (2 * ((k + 1 : ℕ) : ℝ)) * G (h * q) = 0 := by rw [mul_assoc]; exact total
    exact (mul_eq_zero.mp this).resolve_left hk

/-! ### polar coordinates -/

lemma ev_smul {f : MvPolynomial (Fin 4) ℝ} {d : ℕ} (hf : f ∈ PP ℝ d) (t : ℝ) (y : V4) :
    ev f (t • y) = t ^ d * ev f y := by
  unfold ev
  have : (fun i => (t • y) i) = t • (fun i => y i) := by funext i; simp
  rw [this]
  exact (show f.IsHomogeneous d from hf).eval_smul t _

/-- The radial constant `c_d = ∫_{(0,∞)} r^d e^{-r²} r³ dr`. -/
noncomputable def cst (d : ℕ) : ℝ :=
  ∫ r : Ioi (0 : ℝ), r.1 ^ d * rexp (-(r.1 ^ 2)) ∂(Measure.volumeIoiPow 3)

theorem G_eq_sphere {d : ℕ} {f : MvPolynomial (Fin 4) ℝ} (hf : f ∈ PP ℝ d) :
    G f = (∫ u, ev f u ∂(volume : Measure V4).toSphere) * cst d := by
  have hdim : Module.finrank ℝ V4 - 1 = 3 := by rw [finrank_euclideanSpace_fin]
  calc G f = ∫ x : ({(0 : V4)}ᶜ : Set V4), ev f x.1 * gs x.1 ∂((volume : Measure V4).comap (↑)) := by
        unfold G
        rw [integral_subtype_comap (measurableSet_singleton _).compl (fun x => ev f x * gs x),
          restrict_compl_singleton]
    _ = ∫ z, ev f z.1.1 * (z.2.1 ^ d * rexp (-(z.2.1 ^ 2)))
          ∂((volume : Measure V4).toSphere.prod
            (Measure.volumeIoiPow (Module.finrank ℝ V4 - 1))) := by
        rw [← (volume : Measure V4).measurePreserving_homeomorphUnitSphereProd.integral_comp
          (Homeomorph.measurableEmbedding _)
          (fun z => ev f z.1.1 * (z.2.1 ^ d * rexp (-(z.2.1 ^ 2))))]
        congr 1; funext x
        have hx : (x.1 : V4) ≠ 0 := x.2
        have hn : 0 < ‖(x.1 : V4)‖ := norm_pos_iff.mpr hx
        simp only [homeomorphUnitSphereProd_apply_fst_coe, homeomorphUnitSphereProd_apply_snd_coe]
        have e : (x.1 : V4) = ‖(x.1 : V4)‖ • (‖(x.1 : V4)‖⁻¹ • (x.1 : V4)) := by
          rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
        conv_lhs => rw [e, ev_smul hf]
        rw [gs, ← e]
        try simp only [one_smul, div_one]
        ring
    _ = _ := by
        rw [hdim]
        exact integral_prod_mul (fun u : sphere (0 : V4) 1 => ev f u) (fun r : Ioi (0 : ℝ) => r.1 ^ d * rexp (-(r.1 ^ 2)))

theorem cst_eq (d : ℕ) : cst d = ∫ r in Ioi (0 : ℝ), r ^ (d + 3) * rexp (-(r ^ 2)) := by
  unfold cst
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul
      ((measurable_subtype_coe.pow_const _).real_toNNReal),
    integral_subtype_comap measurableSet_Ioi
      (fun a => Real.toNNReal (a ^ 3) • (a ^ d * rexp (-(a ^ 2))))]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  rw [NNReal.smul_def, Real.coe_toNNReal _ (pow_nonneg (le_of_lt hr) _), smul_eq_mul]
  ring

theorem cst_pos (d : ℕ) : 0 < cst d := by
  rw [cst_eq]
  have hint : IntegrableOn (fun r : ℝ => r ^ (d + 3) * rexp (-(r ^ 2))) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_sq (b := 1) one_pos (s := ((d + 3 : ℕ) : ℝ))
      (by have : (0 : ℝ) ≤ ((d + 3 : ℕ) : ℝ) := Nat.cast_nonneg _; linarith)
    refine h.congr_fun (fun r hr => ?_) measurableSet_Ioi
    show r ^ ((d + 3 : ℕ) : ℝ) * rexp (-1 * r ^ 2) = _
    rw [Real.rpow_natCast]; ring_nf
  rw [setIntegral_pos_iff_support_of_nonneg_ae _ hint]
  · have : Function.support (fun r : ℝ => r ^ (d + 3) * rexp (-(r ^ 2))) ∩ Ioi 0 = Ioi 0 := by
      ext r
      simp only [Function.mem_support, mem_inter_iff, mem_Ioi, ne_eq]
      constructor
      · exact fun h => h.2
      · intro hr; exact ⟨(mul_pos (pow_pos hr _) (Real.exp_pos _)).ne', hr⟩
    rw [this, Real.volume_Ioi]; simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have : (0 : ℝ) < r := hr
    exact (mul_pos (pow_pos this _) (Real.exp_pos _)).le

/-! ### orthogonality on the sphere -/

theorem sphere_integral_harm_mul {k l : ℕ} (hl : l < k) {h q : MvPolynomial (Fin 4) ℝ}
    (hh : h ∈ HH ℝ k) (hq : q ∈ PP ℝ l) :
    ∫ u, ev h u * ev q u ∂(volume : Measure V4).toSphere = 0 := by
  have hhq : h * q ∈ PP ℝ (k + l) :=
    (show h.IsHomogeneous k from hh.1).mul (show q.IsHomogeneous l from hq)
  have h0 := G_harm_mul k hh hl hq
  rw [G_eq_sphere hhq] at h0
  have hc := (cst_pos (k + l)).ne'
  have := (mul_eq_zero.mp h0).resolve_right hc
  simpa [ev_mul] using this

/-- **Orthogonality of spherical harmonics** in `L²(S³, σ)`, `σ` the round surface measure:
`∫_{S³} h q dσ = 0` for `h ∈ H_k`, `q ∈ H_l`, `k ≠ l`. -/
theorem sphere_orthogonal {k l : ℕ} (hkl : k ≠ l) {h q : MvPolynomial (Fin 4) ℝ}
    (hh : h ∈ HH ℝ k) (hq : q ∈ HH ℝ l) :
    ∫ u, ev h u * ev q u ∂(volume : Measure V4).toSphere = 0 := by
  rcases Nat.lt_or_gt_of_ne hkl with hlt | hlt
  · have := sphere_integral_harm_mul hlt hq hh.1
    simpa [mul_comm] using this
  · exact sphere_integral_harm_mul hlt hh hq.1

end APEX.S3.Orth
