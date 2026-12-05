import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import APEX.S3.Hopf

/-!
# FBS3R-W092#0: the orthogonal Hopf triad gives a homogeneous isotropic stress tensor

Audit claim `FBS3R-W092#0`: «Ортогональная триада отображений Хопфа даёт однородный изотропный
тензор энергии-импульса (квадратичный сектор ∝ a⁻², квартичный ∝ a⁻⁴).»
Paper (Sec. II–III, eqs. (1), (3)–(6)): `S³ ≅ SU(2)` (unit quaternions) with the unit round
metric, left-invariant orthonormal frame `E_i(q) = q e_i`, `n_a(q) = q e_a q⁻¹`,
`F_a = n_a^* ω_{S²}`; then `Σ_a |dn_a|² = 24`, `F_a = 4θ^b∧θ^c`, `Σ_a |F_a|² = 48`,
`Σ_a (F_a)_{ik}(F_a)_{jk} = 32 δ_ij`, `Σ_a dn_a(E_i)·dn_a(E_j) = 8 δ_ij`, and
`ρ₂ = 12κ/a²`, `p₂ = −4κ/a²`, `ρ₄ = 24λ/a⁴`, `p₄ = 8λ/a⁴`.

## Model (explicit inputs)
* `Q` = real quaternions of `APEX.S3.Hopf` (ℝ⁴ with the Hamilton product); `S³ = {N q = 1}`,
  `N = normSq`.  We work on all of `ℝ⁴ ∖ 0` and get homogeneous polynomial identities in `q`
  (powers of `N q`); on `S³` they become the paper's numbers.
* `e 0, e 1, e 2 = i, j, k`; the target `S² ⊂ Im ℍ = ℝ³`; `n a q = q e_a q̄` (`= q e_a q⁻¹` on S³).
* Left-invariant frame: `flow q i t = q (cos t + sin t e_i) = q·exp(t e_i)` is the flow of the
  left-invariant field `E_i(q) = q e_i` (one-parameter group `flow_flow`, stays on the sphere
  `normSq_flow`, velocity `q e_i` at `t = 0`: `hasDerivAt_flow`).  The frame is orthonormal and
  tangent to `S³` for the Euclidean (= unit round) metric (`frame_orthonormal`, `frame_tangent`),
  with `[E_i, E_j] = 2 E_k` (`e_comm`), i.e. `dθ^a = −2 θ^b∧θ^c` as in the paper.
* `dn i a q := q (e_i e_a − e_a e_i) q̄`; **proved** to be the derivative of `n_a` along the
  flow of `E_i` (`hasDerivAt_n_flow`), i.e. `dn i a = dn_a(E_i)`.
* Area form of the unit `S²`: `ω_n(u, v) = n·(u × v)` (`trip`); `F a i j q := ω_{n_a}(dn_a E_i,
  dn_a E_j) = (n_a^* ω)(E_i, E_j)`.  Norm conventions as in the paper:
  `|dn_a|² = Σ_i |dn_a(E_i)|²`, `|F_a|² = ½ Σ_{i,j} F_{a,ij}²`.
* Stress tensor (input, standard variation of action (2) w.r.t. `g = −dt² + s²γ`, static maps):
  in the orthonormal frame `(∂_t, E_i/s)`,
  `T²_ij = κ(Σ_a ∂̂_i n_a·∂̂_j n_a − ½ δ_ij Σ_a |∂̂ n_a|²)`, `ρ₂ = T²_00 = ½ κ Σ_a |∂̂ n_a|²`,
  `T⁴_ij = λ(Σ_a F̂_{a,ik} F̂_{a,jk} − ¼ δ_ij Σ_a F̂_{a,kl}F̂_{a,kl})`, `ρ₄ = T⁴_00 = ¼λ Σ F̂²`,
  with `∂̂_i = s⁻¹ E_i`, `F̂ = s⁻² F` (static, purely magnetic: `T_{0i} = 0` identically).
  `s` is the FLRW scale factor `a(t)` (renamed to avoid a clash with the triad index).

## Proved (no `sorry`)
* `n_pure`, `normSq_n`: `n_a` maps `S³` to the unit `S²` in `Im ℍ`.
* `hasDerivAt_n_flow`: `d/dt n_a(q e^{t e_i})|₀ = dn i a q`.
* `dn_dot_single`: single map: `dn_a(E_i)·dn_a(E_j) = 4 (δ_ij − δ_ia δ_ja) N²` (rank two, anisotropic).
* `sigma_isotropic`: `Σ_a dn_a(E_i)·dn_a(E_j) = 8 δ_ij N²`; `sigma_density`: `Σ_a |dn_a|² = 24 N²`,
  `sigma_density_single`: `|dn_a|² = 8N²`.
* `F_eq`: `F_a(E_i,E_j) = 4 ε_{aij} N³` (i.e. `F_a = 4θ^b∧θ^c` on S³);
  `quartic_isotropic`: `Σ_a Σ_k F_{a,ik}F_{a,jk} = 32 δ_ij N⁶`; `quartic_density`:
  `Σ_a |F_a|² = 48 N⁶` (`16 N⁶` each).
* `frame_identities_S3`: on `S³` the five identities of eqs. (3)–(4) with the paper's numbers.
* `hopf_triad_stress` (**main**): for every `q ∈ S³` and `s ≠ 0`:
  `T²_ij = (−4κ/s²) δ_ij`, `ρ₂ = 12κ/s²`, `T⁴_ij = (8λ/s⁴) δ_ij`, `ρ₄ = 24λ/s⁴` — the stress tensor
  is pointwise the same at every point (homogeneous) and proportional to `δ_ij` (isotropic), with
  quadratic sector `∝ s⁻²` and quartic sector `∝ s⁻⁴`; `p₂/ρ₂ = −1/3`, `p₄/ρ₄ = 1/3`.
* `continuity_quadratic`, `continuity_quartic`: for any differentiable `s(t) > 0`, each sector
  obeys `ρ̇ + 3(ṡ/s)(ρ + p) = 0`.

## Not formalised (model inputs, stated above)
The derivation of `T_μν` from action (2) (we take the standard sigma-model / Maxwell-type formulas
as definitions), the identification of the frame components with the tensor calculus of the round
metric on a manifold `S³` (we use the frame `E_i(q) = q e_i`, proved orthonormal and tangent in
`ℝ⁴`), and the Euler–Lagrange equations of the triad (not part of this claim).
-/

namespace APEX.Archive.W092c

open APEX.S3.Hopf APEX.S3.Hopf.Q Real

/-- The imaginary units `i, j, k`. -/
def e : Fin 3 → Q := ![⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]

/-- The Hopf map `n_a(q) = q e_a q̄`. -/
def n (a : Fin 3) (q : Q) : Q := q * e a * qconj q

/-- `dn_a(E_i)` at `q`: `q (e_i e_a − e_a e_i) q̄`. -/
def dn (i a : Fin 3) (q : Q) : Q := q * (e i * e a - e a * e i) * qconj q

/-- Euclidean inner product on `ℝ⁴` (restricts to the one of `ℝ³ = Im ℍ`). -/
def dot (p r : Q) : ℝ := p.a * r.a + p.b * r.b + p.c * r.c + p.d * r.d

/-- Area form of the unit `S² ⊂ ℝ³ = Im ℍ`: `ω_n(u, v) = n · (u × v)`. -/
def trip (m u v : Q) : ℝ :=
  m.b * (u.c * v.d - u.d * v.c) + m.c * (u.d * v.b - u.b * v.d) + m.d * (u.b * v.c - u.c * v.b)

/-- `F_a(E_i, E_j) = (n_a^* ω)(E_i, E_j)`. -/
def F (a i j : Fin 3) (q : Q) : ℝ := trip (n a q) (dn i a q) (dn j a q)

/-- Flow of the left-invariant field `E_i`: `t ↦ q (cos t + sin t e_i) = q exp(t e_i)`. -/
noncomputable def flow (q : Q) (i : Fin 3) (t : ℝ) : Q := q * (cos t • (1 : Q) + sin t • e i)

/-- Coordinates in `ℝ⁴` (to use calculus in the normed space `Fin 4 → ℝ`). -/
def toVec (p : Q) : Fin 4 → ℝ := ![p.a, p.b, p.c, p.d]

/-- Levi-Civita symbol on `Fin 3`. -/
noncomputable def eps (a i j : Fin 3) : ℝ := ((a : ℝ) - i) * ((i : ℝ) - j) * ((j : ℝ) - a) / 2

/-! ## Basic structure -/

theorem e_comm : e 0 * e 1 - e 1 * e 0 = (2 : ℝ) • e 2 ∧ e 1 * e 2 - e 2 * e 1 = (2 : ℝ) • e 0 ∧
    e 2 * e 0 - e 0 * e 2 = (2 : ℝ) • e 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [e] <;> norm_num

theorem n_pure (a : Fin 3) (q : Q) : (n a q).a = 0 := by
  fin_cases a <;> simp [n, e] <;> ring

theorem normSq_n (a : Fin 3) (q : Q) : normSq (n a q) = normSq q ^ 2 := by
  rw [n, normSq_mul, normSq_mul, normSq_conj]
  fin_cases a <;> simp [e, normSq] <;> ring

theorem normSq_flow (q : Q) (i : Fin 3) (t : ℝ) : normSq (flow q i t) = normSq q := by
  rw [flow, normSq_mul]
  fin_cases i <;> simp [e, normSq]

theorem flow_zero (q : Q) (i : Fin 3) : flow q i 0 = q := by
  ext <;> simp [flow]

/-- `flow` is a one-parameter group of right translations (the flow of a left-invariant field). -/
theorem flow_flow (q : Q) (i : Fin 3) (s t : ℝ) : flow (flow q i s) i t = flow q i (s + t) := by
  have hu : ∀ u : Q, u.a = 0 → u.b ^ 2 + u.c ^ 2 + u.d ^ 2 = 1 →
      (cos s • (1 : Q) + sin s • u) * (cos t • (1 : Q) + sin t • u) =
        cos (s + t) • (1 : Q) + sin (s + t) • u := by
    intro u h0 h1
    rw [cos_add, sin_add]
    ext <;> simp only [mul_a, mul_b, mul_c, mul_d, add_a, add_b, add_c, add_d, smul_a, smul_b,
      smul_c, smul_d, one_a, one_b, one_c, one_d, h0] <;>
      first | ring1 | linear_combination (-(sin s * sin t)) * h1
  have he : ∀ i : Fin 3, (e i).a = 0 ∧ (e i).b ^ 2 + (e i).c ^ 2 + (e i).d ^ 2 = 1 := by
    intro i; fin_cases i <;> simp [e]
  simp only [flow, mul_assoc]
  rw [hu (e i) (he i).1 (he i).2]

theorem frame_orthonormal (q : Q) (i j : Fin 3) :
    dot (q * e i) (q * e j) = (if i = j then 1 else 0) * normSq q := by
  fin_cases i <;> fin_cases j <;> simp [dot, e, normSq] <;> ring

theorem frame_tangent (q : Q) (i : Fin 3) : dot q (q * e i) = 0 := by
  fin_cases i <;> simp [dot, e] <;> ring

lemma toVec_add (p r : Q) : toVec (p + r) = toVec p + toVec r := by
  funext j; fin_cases j <;> simp [toVec]
lemma toVec_smul (s : ℝ) (p : Q) : toVec (s • p) = s • toVec p := by
  funext j; fin_cases j <;> simp [toVec]

/-- The velocity of `flow q i` at `t = 0` is `E_i(q) = q e_i`. -/
theorem hasDerivAt_flow (q : Q) (i : Fin 3) :
    HasDerivAt (fun t => toVec (flow q i t)) (toVec (q * e i)) 0 := by
  have hf : ∀ t, toVec (flow q i t) = cos t • toVec q + sin t • toVec (q * e i) := by
    intro t; funext j; fin_cases j <;> simp [toVec, flow] <;> ring
  simp only [hf]
  have := ((hasDerivAt_cos 0).smul_const (toVec q)).add ((hasDerivAt_sin 0).smul_const (toVec (q * e i)))
  convert this using 1
  simp

/-- `dn i a q` is the derivative of `n_a` along the flow of `E_i`. -/
theorem hasDerivAt_n_flow (i a : Fin 3) (q : Q) :
    HasDerivAt (fun t => toVec (n a (flow q i t))) (toVec (dn i a q)) 0 := by
  set X := toVec (n a q)
  set Y := toVec (q * e a * qconj (q * e i) + q * e i * e a * qconj q)
  set Z := toVec (q * e i * e a * qconj (q * e i))
  have hf : ∀ t, toVec (n a (flow q i t)) = (cos t ^ 2) • X + (cos t * sin t) • Y + (sin t ^ 2) • Z := by
    intro t; funext j; fin_cases j <;> simp [X, Y, Z, toVec, flow, n] <;> ring
  simp only [hf]
  have h1 : HasDerivAt (fun t => cos t ^ 2) ((2 : ℕ) * cos 0 ^ (2 - 1) * (-sin 0)) 0 :=
    (hasDerivAt_cos 0).pow 2
  have h2 : HasDerivAt (fun t => cos t * sin t) (-sin 0 * sin 0 + cos 0 * cos 0) 0 :=
    (hasDerivAt_cos 0).mul (hasDerivAt_sin 0)
  have h3 : HasDerivAt (fun t => sin t ^ 2) ((2 : ℕ) * sin 0 ^ (2 - 1) * cos 0) 0 :=
    (hasDerivAt_sin 0).pow 2
  have := ((h1.smul_const X).add (h2.smul_const Y)).add (h3.smul_const Z)
  convert this using 1
  · simp only [sin_zero, cos_zero]
    rw [show Y = toVec (dn i a q) from ?_]
    · simp
    simp only [Y]
    congr 1
    fin_cases i <;> fin_cases a <;> ext <;> simp [dn, e] <;> ring

/-! ## The frame identities -/

theorem dn_dot_single (a i j : Fin 3) (q : Q) :
    dot (dn i a q) (dn j a q) =
      4 * ((if i = j then 1 else 0) - (if i = a ∧ j = a then 1 else 0)) * normSq q ^ 2 := by
  fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [dot, dn, e, normSq] <;> ring

theorem sigma_isotropic (i j : Fin 3) (q : Q) :
    ∑ a, dot (dn i a q) (dn j a q) = 8 * (if i = j then 1 else 0) * normSq q ^ 2 := by
  simp only [dn_dot_single, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp <;> ring

theorem sigma_density_single (a : Fin 3) (q : Q) :
    ∑ i, dot (dn i a q) (dn i a q) = 8 * normSq q ^ 2 := by
  simp only [dn_dot_single, Fin.sum_univ_three]
  fin_cases a <;> simp <;> ring

theorem sigma_density (q : Q) : ∑ a, ∑ i, dot (dn i a q) (dn i a q) = 24 * normSq q ^ 2 := by
  rw [Finset.sum_congr rfl (fun a _ => sigma_density_single a q)]
  simp only [Fin.sum_univ_three]; ring

theorem F_eq (a i j : Fin 3) (q : Q) : F a i j q = 4 * eps a i j * normSq q ^ 3 := by
  fin_cases a <;> fin_cases i <;> fin_cases j <;> simp [F, trip, n, dn, e, eps, normSq] <;> ring

theorem quartic_isotropic (i j : Fin 3) (q : Q) :
    ∑ a, ∑ k, F a i k q * F a j k q = 32 * (if i = j then 1 else 0) * normSq q ^ 6 := by
  simp only [F_eq, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [eps] <;> ring

theorem quartic_density_single (a : Fin 3) (q : Q) :
    (1 / 2 : ℝ) * ∑ i, ∑ j, F a i j q ^ 2 = 16 * normSq q ^ 6 := by
  simp only [F_eq, Fin.sum_univ_three]
  fin_cases a <;> simp [eps] <;> ring

theorem quartic_density (q : Q) :
    ∑ a, (1 / 2 : ℝ) * ∑ i, ∑ j, F a i j q ^ 2 = 48 * normSq q ^ 6 := by
  rw [Finset.sum_congr rfl (fun a _ => quartic_density_single a q)]
  simp only [Fin.sum_univ_three]; ring

/-- Eqs. (3)–(4) of the paper on `S³`. -/
theorem frame_identities_S3 (q : Q) (hq : normSq q = 1) :
    (∑ a, ∑ i, dot (dn i a q) (dn i a q) = 24) ∧
    (∀ a i j, F a i j q = 4 * eps a i j) ∧
    (∑ a, (1 / 2 : ℝ) * ∑ i, ∑ j, F a i j q ^ 2 = 48) ∧
    (∀ i j, ∑ a, ∑ k, F a i k q * F a j k q = 32 * (if i = j then 1 else 0)) ∧
    (∀ i j, ∑ a, dot (dn i a q) (dn j a q) = 8 * (if i = j then 1 else 0)) := by
  refine ⟨?_, fun a i j => ?_, ?_, fun i j => ?_, fun i j => ?_⟩
  · rw [sigma_density, hq]; ring
  · rw [F_eq, hq]; ring
  · rw [quartic_density, hq]; ring
  · rw [quartic_isotropic, hq]; ring
  · rw [sigma_isotropic, hq]; ring

/-! ## Stress tensor in the FLRW orthonormal frame -/

/-- `δ_ij`. -/
def δ (i j : Fin 3) : ℝ := if i = j then 1 else 0

/-- Quadratic sector, spatial part `T²_ij` (scale factor `s`, coupling `κ`). -/
noncomputable def T2 (κ s : ℝ) (q : Q) (i j : Fin 3) : ℝ :=
  κ * (∑ a, dot (s⁻¹ • dn i a q) (s⁻¹ • dn j a q) -
    (1 / 2) * δ i j * ∑ a, ∑ k, dot (s⁻¹ • dn k a q) (s⁻¹ • dn k a q))

/-- Quadratic sector energy density `T²_00`. -/
noncomputable def rho2 (κ s : ℝ) (q : Q) : ℝ :=
  (κ / 2) * ∑ a, ∑ k, dot (s⁻¹ • dn k a q) (s⁻¹ • dn k a q)

/-- Quartic sector, spatial part `T⁴_ij` (`F̂ = s⁻² F`). -/
noncomputable def T4 (lam s : ℝ) (q : Q) (i j : Fin 3) : ℝ :=
  lam * (∑ a, ∑ k, (F a i k q / s ^ 2) * (F a j k q / s ^ 2) -
    (1 / 4) * δ i j * ∑ a, ∑ k, ∑ l, (F a k l q / s ^ 2) ^ 2)

/-- Quartic sector energy density `T⁴_00`. -/
noncomputable def rho4 (lam s : ℝ) (q : Q) : ℝ :=
  (lam / 4) * ∑ a, ∑ k, ∑ l, (F a k l q / s ^ 2) ^ 2

lemma dot_smul (s : ℝ) (p r : Q) : dot (s • p) (s • r) = s ^ 2 * dot p r := by
  simp [dot]; ring

/-- **W092#0.** The triad's stress tensor is homogeneous and isotropic, with the quadratic sector
`∝ s⁻²` and the quartic sector `∝ s⁻⁴` (eqs. (5)–(6)). -/
theorem hopf_triad_stress (κ lam s : ℝ) (hs : s ≠ 0) (q : Q) (hq : normSq q = 1) :
    (∀ i j, T2 κ s q i j = (-4 * κ / s ^ 2) * δ i j) ∧ rho2 κ s q = 12 * κ / s ^ 2 ∧
    (∀ i j, T4 lam s q i j = (8 * lam / s ^ 4) * δ i j) ∧ rho4 lam s q = 24 * lam / s ^ 4 := by
  have hd : ∀ i j, ∑ a, dot (s⁻¹ • dn i a q) (s⁻¹ • dn j a q) = 8 * δ i j / s ^ 2 := by
    intro i j
    simp only [dot_smul, ← Finset.mul_sum, sigma_isotropic, hq, δ]
    field_simp
  have hk : ∑ a, ∑ k, dot (s⁻¹ • dn k a q) (s⁻¹ • dn k a q) = 24 / s ^ 2 := by
    rw [Finset.sum_comm]
    simp only [hd, δ, Fin.sum_univ_three]; simp; ring
  have hF : ∀ i j, ∑ a, ∑ k, (F a i k q / s ^ 2) * (F a j k q / s ^ 2) = 32 * δ i j / s ^ 4 := by
    intro i j
    have := quartic_isotropic i j q
    rw [hq] at this
    simp only [div_mul_div_comm, ← Finset.sum_div, δ]
    rw [this]; ring
  have hFF : ∑ a, ∑ k, ∑ l, (F a k l q / s ^ 2) ^ 2 = 96 / s ^ 4 := by
    have := quartic_density q
    rw [hq] at this
    simp only [div_pow, ← Finset.sum_div, ← Finset.mul_sum] at this ⊢
    rw [show (s ^ 2) ^ 2 = s ^ 4 by ring]
    linear_combination (2 / s ^ 4) * this
  refine ⟨fun i j => ?_, ?_, fun i j => ?_, ?_⟩
  · rw [T2, hd, hk]; ring
  · rw [rho2, hk]; ring
  · rw [T4, hF, hFF]; ring
  · rw [rho4, hFF]; ring

/-- Each sector obeys `ρ̇ + 3H(ρ + p) = 0`, `H = ṡ/s` (quadratic sector). -/
theorem continuity_quadratic (κ : ℝ) (s s' : ℝ → ℝ) (t : ℝ) (hs : HasDerivAt s (s' t) t)
    (hpos : s t ≠ 0) :
    HasDerivAt (fun t => 12 * κ / s t ^ 2)
      (-3 * (s' t / s t) * (12 * κ / s t ^ 2 + (-4 * κ / s t ^ 2))) t := by
  have := (hasDerivAt_const t (12 * κ)).div (hs.pow 2) (pow_ne_zero 2 hpos)
  convert this using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

/-- Each sector obeys `ρ̇ + 3H(ρ + p) = 0`, `H = ṡ/s` (quartic sector). -/
theorem continuity_quartic (lam : ℝ) (s s' : ℝ → ℝ) (t : ℝ) (hs : HasDerivAt s (s' t) t)
    (hpos : s t ≠ 0) :
    HasDerivAt (fun t => 24 * lam / s t ^ 4)
      (-3 * (s' t / s t) * (24 * lam / s t ^ 4 + 8 * lam / s t ^ 4)) t := by
  have := (hasDerivAt_const t (24 * lam)).div (hs.pow 4) (pow_ne_zero 4 hpos)
  convert this using 1
  simp only [Pi.pow_apply]
  field_simp
  ring

end APEX.Archive.W092c

