import APEX.S3.Sphere

/-!
# Spectrum of the Berger spheres (bigraded harmonic polynomials)

Complex coordinates on `ℝ⁴ = ℂ²`: `z₁ = x₀ + i x₁`, `z₂ = x₂ + i x₃` and their conjugates
`w₁ = z̄₁`, `w₂ = z̄₂` are used as the four independent variables `X 0 = z₁`, `X 1 = z₂`,
`X 2 = w₁`, `X 3 = w₂` (any field `K` of characteristic `0`).  In these variables
`Δ_{ℝ⁴} = 4 Δ'` with `Δ' = ∂_{z₁}∂_{w₁} + ∂_{z₂}∂_{w₂}`, `|x|² = ρ = z₁w₁ + z₂w₂`, the Euler field is
`E = E_z + E_w`, and the Hopf field is `V = i (E_z − E_w)`, so `V² = −(E_z − E_w)²`.

* `PB p q`: bihomogeneous polynomials of bidegree `(p, q)`; `finrank_PB : dim = (p+1)(q+1)`.
* `dlap_rho_mul`: `Δ'(ρ f) = (p+q+2) f + ρ Δ' f` on `P_{p,q}`.
* `dlapOn_surjective`: `Δ' : P_{p+1,q+1} → P_{p,q}` is onto.
* `finrank_HB`: `dim H_{p,q} = p + q + 1` (`H_{p,q} = P_{p,q} ∩ ker Δ'`).
* `sphLapB_of_harmonic`, `hopf2_of_mem`: on `H_{p,q}`, the round spherical Laplacian
  `ρ·4Δ' − E² − 2E` acts as `−k(k+2)` (`k = p+q`) and `V²` as `−(p−q)²`.
* **`berger_eigen`**: the Berger Laplacian `Δ_t = Δ_{S³} + (t⁻² − 1) V²` acts on `H_{p,q}` by
  `−(k(k+2) + (t⁻² − 1)(p − q)²)`.
* **`berger_multiplicity`**: `Σ_{p+q=k} dim H_{p,q} = (k+1)²`, with `dim H_{p,q} = k+1` for each
  of the `k+1` values `j = q`, so the eigenvalue `k(k+2) + (t⁻²−1)(k−2j)²` has the listed
  multiplicities.

The identification of the Berger Laplace–Beltrami operator with `Δ_{S³} + (t⁻² − 1) V²`
(fibres of length `2πt`) is the standard formula for a canonical variation of the Hopf
fibration; it is used here as the definition `bergerLap`.
-/

open MvPolynomial

namespace APEX.S3.Berger

open APEX.S3.Sphere (Poly4 isWeightedHomogeneous_pderiv' sum_weight_X_mul_pderiv')

variable {K : Type*} [Field K] [CharZero K]

/-- `z`-weight and `w`-weight of the four variables. -/
def wz : Fin 4 → ℕ := ![1, 1, 0, 0]
def ww : Fin 4 → ℕ := ![0, 0, 1, 1]

variable (K) in
/-- Bihomogeneous polynomials of bidegree `(p, q)`. -/
noncomputable def PB (p q : ℕ) : Submodule K (Poly4 K) :=
  weightedHomogeneousSubmodule K wz p ⊓ weightedHomogeneousSubmodule K ww q

lemma mem_PB {f : Poly4 K} {p q : ℕ} :
    f ∈ PB K p q ↔ f.IsWeightedHomogeneous wz p ∧ f.IsWeightedHomogeneous ww q := by
  simp [PB, mem_weightedHomogeneousSubmodule]

/-- `Δ' = ∂_{z₁}∂_{w₁} + ∂_{z₂}∂_{w₂}`. -/
noncomputable def dlap (f : Poly4 K) : Poly4 K := pderiv 0 (pderiv 2 f) + pderiv 1 (pderiv 3 f)

variable (K) in
/-- `ρ = z₁ w₁ + z₂ w₂ = |x|²`. -/
noncomputable def rho : Poly4 K := X 0 * X 2 + X 1 * X 3

noncomputable def Ez (f : Poly4 K) : Poly4 K := X 0 * pderiv 0 f + X 1 * pderiv 1 f
noncomputable def Ew (f : Poly4 K) : Poly4 K := X 2 * pderiv 2 f + X 3 * pderiv 3 f

lemma Ez_of_mem {f : Poly4 K} {p q : ℕ} (hf : f ∈ PB K p q) : Ez f = (p : Poly4 K) * f := by
  have h := sum_weight_X_mul_pderiv' (mem_PB.mp hf).1
  simp [Fin.sum_univ_four, wz] at h
  rw [Ez, h]

lemma Ew_of_mem {f : Poly4 K} {p q : ℕ} (hf : f ∈ PB K p q) : Ew f = (q : Poly4 K) * f := by
  have h := sum_weight_X_mul_pderiv' (mem_PB.mp hf).2
  simp [Fin.sum_univ_four, ww] at h
  rw [Ew, h]

/-- `∂ᵢ` kills polynomials of weight `0` in a variable of positive weight. -/
lemma pderiv_eq_zero_of_weight_zero {w : Fin 4 → ℕ} {f : Poly4 K}
    (h : f.IsWeightedHomogeneous w 0) {i : Fin 4} (hi : 0 < w i) : pderiv i f = 0 := by
  rw [← mem_weightedHomogeneousSubmodule, weightedHomogeneousSubmodule_eq_finsupp_supported,
    AddMonoidAlgebra.supported_eq_span_single] at h
  refine Submodule.span_induction ?_ ?_ (fun p q _ _ hp hq ↦ ?_) (fun r p _ h ↦ ?_) h
  · rintro _ ⟨m, hm, rfl⟩
    have hm' : Finsupp.weight w m = 0 := hm
    have hmi : m i = 0 := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at hm'
      have := (Finset.sum_eq_zero_iff.mp hm') i (Finset.mem_univ _)
      rw [smul_eq_mul] at this
      rcases Nat.mul_eq_zero.mp this with h | h
      · exact h
      · omega
    simp only
    rw [MvPolynomial.single_eq_monomial, pderiv_monomial, hmi, Nat.cast_zero, mul_zero, monomial_zero]
  · simp
  · rw [map_add, hp, hq, add_zero]
  · rw [(pderiv i).map_smul, h, smul_zero]

lemma pderiv_mem_PB_z {f : Poly4 K} {p q : ℕ} (hf : f ∈ PB K (p + 1) q) (i : Fin 4)
    (hi : i = 0 ∨ i = 1) : pderiv i f ∈ PB K p q := by
  obtain ⟨h1, h2⟩ := mem_PB.mp hf
  rcases hi with rfl | rfl
  · exact mem_PB.mpr ⟨isWeightedHomogeneous_pderiv' h1 (by simp [wz]),
      isWeightedHomogeneous_pderiv' h2 (by simp [ww])⟩
  · exact mem_PB.mpr ⟨isWeightedHomogeneous_pderiv' h1 (by simp [wz]),
      isWeightedHomogeneous_pderiv' h2 (by simp [ww])⟩

lemma pderiv_mem_PB_w {f : Poly4 K} {p q : ℕ} (hf : f ∈ PB K p (q + 1)) (i : Fin 4)
    (hi : i = 2 ∨ i = 3) : pderiv i f ∈ PB K p q := by
  obtain ⟨h1, h2⟩ := mem_PB.mp hf
  rcases hi with rfl | rfl
  · exact mem_PB.mpr ⟨isWeightedHomogeneous_pderiv' h1 (by simp [wz]),
      isWeightedHomogeneous_pderiv' h2 (by simp [ww])⟩
  · exact mem_PB.mpr ⟨isWeightedHomogeneous_pderiv' h1 (by simp [wz]),
      isWeightedHomogeneous_pderiv' h2 (by simp [ww])⟩

lemma dlap_mem {f : Poly4 K} {p q : ℕ} (hf : f ∈ PB K (p + 1) (q + 1)) : dlap f ∈ PB K p q := by
  unfold dlap
  refine Submodule.add_mem _ ?_ ?_
  · exact pderiv_mem_PB_z (pderiv_mem_PB_w hf 2 (Or.inl rfl)) 0 (Or.inl rfl)
  · exact pderiv_mem_PB_z (pderiv_mem_PB_w hf 3 (Or.inr rfl)) 1 (Or.inr rfl)

lemma dlap_eq_zero_left {f : Poly4 K} {q : ℕ} (hf : f ∈ PB K 0 q) : dlap f = 0 := by
  have h0 := (mem_PB.mp hf).1
  unfold dlap
  rw [pderiv_comm 0 2, pderiv_comm 1 3,
    pderiv_eq_zero_of_weight_zero h0 (i := 0) (by simp [wz]),
    pderiv_eq_zero_of_weight_zero h0 (i := 1) (by simp [wz]), map_zero, map_zero, add_zero]

lemma dlap_eq_zero_right {f : Poly4 K} {p : ℕ} (hf : f ∈ PB K p 0) : dlap f = 0 := by
  have h0 := (mem_PB.mp hf).2
  unfold dlap
  rw [pderiv_eq_zero_of_weight_zero h0 (i := 2) (by simp [ww]),
    pderiv_eq_zero_of_weight_zero h0 (i := 3) (by simp [ww]), map_zero, map_zero, add_zero]

lemma rho_mul_mem {f : Poly4 K} {p q : ℕ} (hf : f ∈ PB K p q) :
    rho K * f ∈ PB K (p + 1) (q + 1) := by
  obtain ⟨h1, h2⟩ := mem_PB.mp hf
  have r1 : (rho K).IsWeightedHomogeneous wz 1 := by
    unfold rho
    refine IsWeightedHomogeneous.add ?_ ?_
    · have := (isWeightedHomogeneous_X K wz (0 : Fin 4)).mul (isWeightedHomogeneous_X K wz (2 : Fin 4))
      simpa [wz] using this
    · have := (isWeightedHomogeneous_X K wz (1 : Fin 4)).mul (isWeightedHomogeneous_X K wz (3 : Fin 4))
      simpa [wz] using this
  have r2 : (rho K).IsWeightedHomogeneous ww 1 := by
    unfold rho
    refine IsWeightedHomogeneous.add ?_ ?_
    · have := (isWeightedHomogeneous_X K ww (0 : Fin 4)).mul (isWeightedHomogeneous_X K ww (2 : Fin 4))
      simpa [ww] using this
    · have := (isWeightedHomogeneous_X K ww (1 : Fin 4)).mul (isWeightedHomogeneous_X K ww (3 : Fin 4))
      simpa [ww] using this
  refine mem_PB.mpr ⟨?_, ?_⟩
  · have := r1.mul h1; rwa [add_comm] at this
  · have := r2.mul h2; rwa [add_comm] at this

/-- `Δ'(ρ f) = 2 f + E_z f + E_w f + ρ Δ' f`. -/
lemma dlap_rho_mul (f : Poly4 K) :
    dlap (rho K * f) = 2 * f + Ez f + Ew f + rho K * dlap f := by
  unfold dlap rho Ez Ew
  simp only [Derivation.leibniz, map_add, smul_eq_mul, pderiv_X,
    Pi.single_apply]
  simp
  ring

lemma dlap_rho_mul_of_mem {f : Poly4 K} {p q : ℕ} (hf : f ∈ PB K p q) :
    dlap (rho K * f) = ((p + q + 2 : ℕ) : Poly4 K) * f + rho K * dlap f := by
  rw [dlap_rho_mul, Ez_of_mem hf, Ew_of_mem hf]; push_cast; ring

lemma dlap_add (f g : Poly4 K) : dlap (f + g) = dlap f + dlap g := by
  simp [dlap]; ring
lemma dlap_sub (f g : Poly4 K) : dlap (f - g) = dlap f - dlap g := by
  simp [dlap]; ring
lemma dlap_C_mul (a : K) (f : Poly4 K) : dlap (C a * f) = C a * dlap f := by
  simp [dlap, Derivation.leibniz, pderiv_C]; ring

/-- Surjectivity of `f ↦ Δ'(ρ f) + c f` on `P_{p,q}` (induction on `min(p,q)`). -/
theorem dlap_rho_add_surj : ∀ (m : ℕ) (p q : ℕ), min p q = m → ∀ c : ℕ, ∀ f ∈ PB K p q,
    ∃ g ∈ PB K p q, dlap (rho K * g) + C (c : K) * g = f := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m IH =>
  intro p q hm c f hf
  obtain ⟨a, ha_def⟩ : ∃ a : K, a = ((p + q + 2 + c : ℕ) : K) := ⟨_, rfl⟩
  have ha : a ≠ 0 := by rw [ha_def]; exact Nat.cast_ne_zero.mpr (by omega)
  have hCa : C a = ((p + q + 2 : ℕ) : Poly4 K) + C (c : K) := by
    rw [ha_def, map_natCast, map_natCast]; push_cast; ring
  have hinv : (C a * C a⁻¹ : Poly4 K) = 1 := by rw [← map_mul, mul_inv_cancel₀ ha, map_one]
  by_cases h0 : p = 0 ∨ q = 0
  · have hlf : dlap f = 0 := by
      rcases h0 with rfl | rfl
      · exact dlap_eq_zero_left hf
      · exact dlap_eq_zero_right hf
    have hg : C a⁻¹ * f ∈ PB K p q := by
      simpa [smul_eq_C_mul] using Submodule.smul_mem _ a⁻¹ hf
    refine ⟨C a⁻¹ * f, hg, ?_⟩
    have hl := dlap_rho_mul_of_mem hg
    rw [dlap_C_mul, hlf, mul_zero, mul_zero, add_zero] at hl
    linear_combination hl - C a⁻¹ * f * hCa + f * hinv
  · push Not at h0
    obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
    have hm' : min p' q' < m := by rw [← hm]; omega
    have hΔf : dlap f ∈ PB K p' q' := dlap_mem hf
    obtain ⟨g', hg'P, hg'⟩ := IH _ hm' p' q' rfl 0 (dlap f) hΔf
    rw [Nat.cast_zero, map_zero, zero_mul, add_zero] at hg'
    have hhP : f - rho K * g' ∈ PB K (p' + 1) (q' + 1) := Submodule.sub_mem _ hf (rho_mul_mem hg'P)
    have hh : dlap (f - rho K * g') = 0 := by rw [dlap_sub, hg', sub_self]
    obtain ⟨g'', hg''P, hg''⟩ := IH _ hm' p' q' rfl (p' + 1 + (q' + 1) + 2 + c) g' hg'P
    rw [← ha_def] at hg''
    have h1 : C a⁻¹ * (f - rho K * g') ∈ PB K (p' + 1) (q' + 1) := by
      simpa [smul_eq_C_mul] using Submodule.smul_mem _ a⁻¹ hhP
    have hgP : C a⁻¹ * (f - rho K * g') + rho K * g'' ∈ PB K (p' + 1) (q' + 1) :=
      Submodule.add_mem _ h1 (rho_mul_mem hg''P)
    refine ⟨_, hgP, ?_⟩
    have hl := dlap_rho_mul_of_mem hgP
    have hlg : dlap (C a⁻¹ * (f - rho K * g') + rho K * g'') = dlap (rho K * g'') := by
      rw [dlap_add, dlap_C_mul, hh, mul_zero, zero_add]
    rw [hlg] at hl
    linear_combination hl - (C a⁻¹ * (f - rho K * g') + rho K * g'') * hCa
      + (f - rho K * g') * hinv + rho K * hg''

/-! ## Dimensions -/

/-- The bidegree-`(p,q)` exponents. -/
def SB (p q : ℕ) : Set (Fin 4 →₀ ℕ) := {d | d 0 + d 1 = p ∧ d 2 + d 3 = q}

lemma weight_wz (d : Fin 4 →₀ ℕ) : Finsupp.weight wz d = d 0 + d 1 := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_four, wz]

lemma weight_ww (d : Fin 4 →₀ ℕ) : Finsupp.weight ww d = d 2 + d 3 := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_four, ww]

lemma PB_eq_supported (p q : ℕ) : PB K p q = AddMonoidAlgebra.supported K K (SB p q) := by
  ext f
  simp only [PB, Submodule.mem_inf, weightedHomogeneousSubmodule_eq_finsupp_supported,
    AddMonoidAlgebra.mem_supported, SB, Set.subset_def, Set.mem_ofPred_eq, weight_wz, weight_ww]
  constructor
  · rintro ⟨h1, h2⟩ d hd; exact ⟨h1 d hd, h2 d hd⟩
  · intro h; exact ⟨fun d hd => (h d hd).1, fun d hd => (h d hd).2⟩

/-- `SB p q ≃ Fin (p+1) × Fin (q+1)`, `d ↦ (d₀, d₂)`. -/
noncomputable def SBequiv (p q : ℕ) : SB p q ≃ Fin (p + 1) × Fin (q + 1) where
  toFun d := (⟨d.1 0, by have := d.2.1; omega⟩, ⟨d.1 2, by have := d.2.2; omega⟩)
  invFun ab := ⟨Finsupp.equivFunOnFinite.symm ![ab.1.1, p - ab.1.1, ab.2.1, q - ab.2.1], by
    have h1 := ab.1.2; have h2 := ab.2.2
    simp only [SB, Set.mem_ofPred_eq]
    simp; omega⟩
  left_inv d := by
    obtain ⟨d, h1, h2⟩ := d
    apply Subtype.ext
    ext i
    fin_cases i <;> simp <;> omega
  right_inv ab := by
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := ab
    simp

theorem finrank_PB (p q : ℕ) : Module.finrank K (PB K p q) = (p + 1) * (q + 1) := by
  classical
  rw [(LinearEquiv.ofEq _ _ (PB_eq_supported p q)).finrank_eq,
    (AddMonoidAlgebra.supportedEquivFinsupp (R := K) (SB p q)).finrank_eq,
    (Finsupp.domLCongr (M := K) (R := K) (SBequiv p q)).finrank_eq, Module.finrank_finsupp_self,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

instance (p q : ℕ) : FiniteDimensional K (PB K p q) :=
  Module.finite_of_finrank_pos (by rw [finrank_PB]; positivity)

variable (K) in
/-- `Δ'` as a linear map. -/
noncomputable def dlapL : Poly4 K →ₗ[K] Poly4 K where
  toFun := dlap
  map_add' := dlap_add
  map_smul' c f := by rw [smul_eq_C_mul, dlap_C_mul, smul_eq_C_mul]; rfl

variable (K) in
/-- `Δ' : P_{p+1,q+1} → P_{p,q}`. -/
noncomputable def dlapOn (p q : ℕ) : PB K (p + 1) (q + 1) →ₗ[K] PB K p q :=
  ((dlapL K).domRestrict _).codRestrict _ fun f => dlap_mem f.2

theorem dlapOn_surjective (p q : ℕ) : Function.Surjective (dlapOn K p q) := by
  rintro ⟨f, hf⟩
  obtain ⟨g, hgP, hg⟩ := dlap_rho_add_surj (min p q) p q rfl 0 f hf
  rw [Nat.cast_zero, map_zero, zero_mul, add_zero] at hg
  exact ⟨⟨rho K * g, rho_mul_mem hgP⟩, Subtype.ext hg⟩

variable (K) in
/-- Harmonic bihomogeneous polynomials `H_{p,q}`. -/
noncomputable def HB (p q : ℕ) : Submodule K (Poly4 K) := PB K p q ⊓ LinearMap.ker (dlapL K)

lemma finrank_HB_eq_ker (p q : ℕ) :
    Module.finrank K (HB K (p + 1) (q + 1)) = Module.finrank K (LinearMap.ker (dlapOn K p q)) := by
  have e := Submodule.equivMapOfInjective (PB K (p + 1) (q + 1)).subtype Subtype.val_injective
    (LinearMap.ker (dlapOn K p q))
  have hEq : Submodule.map (PB K (p + 1) (q + 1)).subtype (LinearMap.ker (dlapOn K p q))
      = HB K (p + 1) (q + 1) := by
    ext f
    rw [HB, Submodule.mem_inf, LinearMap.mem_ker, Submodule.mem_map]
    simp only [LinearMap.mem_ker, Submodule.subtype_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, by simpa [dlapOn, dlapL] using congrArg Subtype.val hy⟩
    · rintro ⟨hfP, hf0⟩
      exact ⟨⟨f, hfP⟩, Subtype.ext (by simpa [dlapOn, dlapL] using hf0), rfl⟩
  rw [e.finrank_eq, (LinearEquiv.ofEq _ _ hEq).finrank_eq]

/-- **`dim H_{p,q} = p + q + 1`.** -/
theorem finrank_HB (p q : ℕ) : Module.finrank K (HB K p q) = p + q + 1 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have : HB K 0 q = PB K 0 q :=
      le_antisymm inf_le_left fun f hf => ⟨hf, by
        show dlapL K f = 0; exact dlap_eq_zero_left hf⟩
    rw [this, finrank_PB]; ring
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · have : HB K p 0 = PB K p 0 :=
      le_antisymm inf_le_left fun f hf => ⟨hf, by
        show dlapL K f = 0; exact dlap_eq_zero_right hf⟩
    rw [this, finrank_PB]; ring
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  rw [finrank_HB_eq_ker]
  have h := LinearMap.finrank_range_add_finrank_ker (dlapOn K p' q')
  rw [LinearMap.range_eq_top.mpr (dlapOn_surjective p' q'), finrank_top, finrank_PB,
    finrank_PB] at h
  have : (p' + 1 + 1) * (q' + 1 + 1) = (p' + 1) * (q' + 1) + (p' + 1 + (q' + 1) + 1) := by ring
  omega

/-! ## Eigenvalues -/

/-- Euler field `E = E_z + E_w`. -/
noncomputable def Eul (f : Poly4 K) : Poly4 K := Ez f + Ew f

/-- Round spherical Laplacian in complex coordinates: `ρ · 4Δ' − E² − 2E`. -/
noncomputable def sphLapB (f : Poly4 K) : Poly4 K :=
  rho K * (4 * dlap f) - Eul (Eul f) - 2 * Eul f

/-- `−V² = (E_z − E_w)²` (the square of the Hopf field, up to sign). -/
noncomputable def hopfSq (f : Poly4 K) : Poly4 K := Ez (Ez f - Ew f) - Ew (Ez f - Ew f)

lemma natCast_mul_mem {f : Poly4 K} {p q : ℕ} (hf : f ∈ PB K p q) (n : ℕ) :
    (n : Poly4 K) * f ∈ PB K p q := by
  have := Submodule.smul_mem (PB K p q) (n : K) hf
  rwa [smul_eq_C_mul, map_natCast] at this

lemma intCast_mul_mem {f : Poly4 K} {p q : ℕ} (hf : f ∈ PB K p q) (n : ℤ) :
    (n : Poly4 K) * f ∈ PB K p q := by
  have := Submodule.smul_mem (PB K p q) (n : K) hf
  rwa [smul_eq_C_mul, map_intCast] at this

theorem sphLapB_of_harmonic {f : Poly4 K} {p q : ℕ} (hf : f ∈ HB K p q) :
    sphLapB f = -(((p + q) * (p + q + 2) : ℕ) : Poly4 K) * f := by
  obtain ⟨hP, hΔ⟩ := hf
  have hΔ' : dlap f = 0 := hΔ
  have hE : Eul f = ((p + q : ℕ) : Poly4 K) * f := by
    rw [Eul, Ez_of_mem hP, Ew_of_mem hP]; push_cast; ring
  have hE2 : Eul (((p + q : ℕ) : Poly4 K) * f) = ((p + q : ℕ) : Poly4 K) * (((p + q : ℕ) : Poly4 K) * f) :=
    by
      have hm := natCast_mul_mem hP (p + q)
      rw [Eul, Ez_of_mem hm, Ew_of_mem hm]; push_cast; ring
  rw [sphLapB, hΔ', hE, hE2]; push_cast; ring

theorem hopfSq_of_mem {f : Poly4 K} {p q : ℕ} (hf : f ∈ PB K p q) :
    hopfSq f = (((p : ℤ) - q) ^ 2 : ℤ) * f := by
  have h1 : Ez f - Ew f = (((p : ℤ) - q : ℤ) : Poly4 K) * f := by
    rw [Ez_of_mem hf, Ew_of_mem hf]; push_cast; ring
  have hm := intCast_mul_mem hf ((p : ℤ) - q)
  rw [hopfSq, h1, Ez_of_mem hm, Ew_of_mem hm]; push_cast; ring

/-- The Berger Laplacian `Δ_t = Δ_{S³} + (t⁻² − 1) V² = Δ_{S³} − s (E_z − E_w)²`,
`s = t⁻² − 1`. -/
noncomputable def bergerLap (s : K) (f : Poly4 K) : Poly4 K := sphLapB f - C s * hopfSq f

/-- **Berger spectrum.**  On `H_{p,q}` (`k = p + q`) the Berger Laplacian acts by
`−(k(k+2) + s (p − q)²)`, `s = t⁻² − 1`. -/
theorem berger_eigen (s : K) {f : Poly4 K} {p q : ℕ} (hf : f ∈ HB K p q) :
    bergerLap s f = -C ((((p + q) * (p + q + 2) : ℕ) : K) + s * (((p : ℤ) - q) ^ 2 : ℤ)) * f := by
  rw [bergerLap, sphLapB_of_harmonic hf, hopfSq_of_mem hf.1]
  simp only [map_add, map_mul, map_natCast, map_intCast]
  ring

/-- **Multiplicities.** For each `k`, the `k + 1` spaces `H_{k−j, j}` (`j = 0, …, k`), on which
`−Δ_t = k(k+2) + (t⁻²−1)(k − 2j)²`, each have dimension `k + 1`; together `(k+1)²`. -/
theorem berger_multiplicity (k : ℕ) :
    (∀ j, j ≤ k → Module.finrank K (HB K (k - j) j) = k + 1) ∧
    ∑ j ∈ Finset.range (k + 1), Module.finrank K (HB K (k - j) j) = (k + 1) ^ 2 := by
  have h : ∀ j, j ≤ k → Module.finrank K (HB K (k - j) j) = k + 1 := by
    intro j hj; rw [finrank_HB]; omega
  refine ⟨h, ?_⟩
  rw [Finset.sum_congr rfl fun j hj => h j (by simp at hj; omega)]
  simp [sq]

/-- `(p − q)² = (k − 2j)²` with `k = p + q`, `j = q`. -/
lemma bidegree_shift (p q : ℕ) : (((p : ℤ) - q) ^ 2) = (((p + q : ℕ) : ℤ) - 2 * q) ^ 2 := by
  push_cast; ring

end APEX.S3.Berger
