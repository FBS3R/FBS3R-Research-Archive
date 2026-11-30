import APEX.PXP.Walks
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# FBS3R-W097#3: exact weighted fourth-moment (flux) certificate in `O(n)` (Thm 2.1)

Paper (W097, *Rational Spectral Hierarchies and Matrix-Free Gauge Certificates*, Thm 2.1):
on `ℓ²(𝒞ₙ)` (`𝒞ₙ` = Fibonacci cube, `APEX.PXP.Cfg n`) let `H_{n,φ}` have an arbitrary real static
diagonal `V_s`, and raising matrix elements `⟨s+e_i|H_{n,φ}|s⟩ = J_i exp(iφ Σ_{j>i} s_j)` for every
legal raising flip at `i` (lowering = Hermitian conjugate). With `w_i = J_i²`,
`R₁ = R₂ = 0`, `R_j = R_{j−1} + R_{j−2} + w_{j−2}F_{j−2}`, `S_n = Σ_{j=3}^n w_j F_{n−j+1} R_j`:
`Tr H_{n,φ}⁴ − Tr H_{n,0}⁴ = 8(cos φ − 1) S_n`.

## Definitions
* `Rs ω J k` (raising at site `k`, phase `ω^{#excited right of k}`), `Rw ω J = Σ_k Rs ω J k`,
  `Hphi ω J V = diag V + Rw + Rwᴴ`. `Hphi_apply_up/down/diag/other`, `Hphi_isHermitian` show that
  these are exactly the paper's matrix elements (`ω = e^{iφ}`).
* `Rrec`, `Scert` : the paper's linear recursion and certificate (`O(n)` operations).

## Proof (all kernel-checked)
1. Generic (any finite basis graded by a degree `deg`): `trace_four`: for `H = D + R + Rᴴ` with
   `D` real diagonal and `R` raising the degree by one,
   `Tr H⁴ = Tr D⁴ + 4Tr D²K² + 2Tr DKDK + 4Tr R²R†² + 2Tr (RR†)²` (`K = R + R†`; odd words vanish
   by the parity operator, unbalanced words by the grading). `trace_four_diff`: if `|R'_{ts}| =
   |R_{ts}|` and common lower neighbours are unique (`UQ`), only `Tr R²R†²` changes.
2. Fibonacci cube: `Rs_comm`: `R_iR_j = ω R_jR_i` (`i < j`, the flux through each square),
   `Rs_sq`: `R_i² = 0`, hence `Rw_sq`: `R² = (1 + ω)M` with `M = Σ_{i<j} R_jR_i`, and
   `Tr R²R†² = |1+ω|² Σ_{v∈𝒞ₙ} Σ_{i<j, v_i=v_j=1} w_iw_j` (`trace_RRLL_eq`).
   `flux_trace_omega`: `Tr H_ω⁴ − Tr H_1⁴ = 8(Re ω − 1) E` for every unit `ω`.
3. Counting: `Eflux_eq_Scert`: `E = S_n`, via the two-site transfer decomposition of legal words
   (`LS_two`) and the recursions for `|𝒞ₙ|`, `Σe₁`, `Σe₂`. Byproduct `card_Cfg`: `|𝒞ₙ| = F_{n+2}`.
4. **`weighted_fourth_moment_certificate`**: the paper's identity, for all `n`, all real `J`,
   all real diagonals `V`, all real `φ`.

Remark: the closure-plan paraphrase "`Tr((A_n + diag d)^4) = linearCertificate n d`" is not
the paper's statement (for an arbitrary diagonal `d` on `F_{n+2}` states no `O(n)` formula can
exist); the theorem of the paper is the phase-response identity proved here.
-/

open Matrix Finset

set_option linter.unusedSectionVars false

namespace APEX.Archive.W097

section Generic
variable {ι : Type} [Fintype ι] [DecidableEq ι] (deg : ι → ℕ)

/-- `X` raises the degree by `d`. -/
def Hom (d : ℤ) (X : Matrix ι ι ℂ) : Prop := ∀ t s, X t s ≠ 0 → (deg t : ℤ) = deg s + d

variable {deg}

lemma Hom.mul {d e : ℤ} {X Y : Matrix ι ι ℂ} (hX : Hom deg d X) (hY : Hom deg e Y) :
    Hom deg (d + e) (X * Y) := by
  intro t s h
  rw [Matrix.mul_apply] at h
  obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 := hX t u (left_ne_zero_of_mul hu)
  have h2 := hY u s (right_ne_zero_of_mul hu)
  omega

lemma Hom.trace_eq_zero {d : ℤ} {X : Matrix ι ι ℂ} (hX : Hom deg d X) (hd : d ≠ 0) :
    trace X = 0 := by
  refine Finset.sum_eq_zero fun s _ => ?_
  by_contra h
  have := hX s s h
  omega

lemma Hom.conjTranspose {d : ℤ} {X : Matrix ι ι ℂ} (hX : Hom deg d X) : Hom deg (-d) Xᴴ := by
  intro t s h
  have : X s t ≠ 0 := by
    intro h0; apply h; simp [conjTranspose_apply, h0]
  have := hX s t this
  omega

lemma Hom.sum {d : ℤ} {κ : Type} [Fintype κ] {X : κ → Matrix ι ι ℂ} (hX : ∀ k, Hom deg d (X k)) :
    Hom deg d (∑ k, X k) := by
  intro t s h
  rw [Matrix.sum_apply] at h
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact hX k t s hk

/-- Parity operator. -/
def Sg (deg : ι → ℕ) : Matrix ι ι ℂ := diagonal fun s => (-1) ^ deg s

lemma Sg_mul_Sg : Sg deg * Sg deg = 1 := by
  rw [Sg, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext s; rw [← pow_add, ← two_mul, pow_mul]; norm_num

lemma Sg_conj_diag (V : ι → ℂ) : Sg deg * diagonal V * Sg deg = diagonal V := by
  rw [Sg, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1; funext s
  rw [mul_comm, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num

lemma Sg_conj_odd {X : Matrix ι ι ℂ} {d : ℤ} (hX : Hom deg d X) (hd : Odd d) :
    Sg deg * X * Sg deg = -X := by
  ext t s
  rw [Sg, mul_diagonal, diagonal_mul, Matrix.neg_apply]
  by_cases h : X t s = 0
  · simp [h]
  · have e := hX t s h
    obtain ⟨r, hr⟩ := hd
    have : (-1 : ℂ) ^ deg t * (-1) ^ deg s = -1 := by
      rw [← pow_add]
      have : deg t + deg s = 2 * deg s + 2 * r.toNat + 1 ∨ deg s + deg t = 2 * deg t + 2 * (-r - 1).toNat + 1 := by
        omega
      rcases this with h1 | h1
      · rw [h1, pow_succ, pow_add, pow_mul, pow_mul]; norm_num
      · rw [add_comm, h1, pow_succ, pow_add, pow_mul, pow_mul]; norm_num
    linear_combination (X t s) * this

lemma trace_conj4 (A B C E : Matrix ι ι ℂ) :
    trace (A * B * C * E) = trace ((Sg deg * A * Sg deg) * (Sg deg * B * Sg deg) *
      (Sg deg * C * Sg deg) * (Sg deg * E * Sg deg)) := by
  have hS : ∀ X : Matrix ι ι ℂ, Sg deg * (Sg deg * X) = X := by
    intro X; rw [← Matrix.mul_assoc, Sg_mul_Sg, Matrix.one_mul]
  rw [eq_comm]
  simp only [Matrix.mul_assoc, hS]
  rw [trace_mul_comm]
  simp only [Matrix.mul_assoc, Sg_mul_Sg, Matrix.mul_one]

lemma tr_neg_self {x : ℂ} (h : x = -x) : x = 0 := by linear_combination h / 2

omit [DecidableEq ι] in
lemma rot (A B C E : Matrix ι ι ℂ) : trace (A * B * C * E) = trace (E * A * B * C) := by
  rw [trace_mul_comm]; simp only [Matrix.mul_assoc]

lemma expand4 (D K : Matrix ι ι ℂ) : trace ((D + K) ^ 4) =
    trace (D*D*D*D) + trace (D*D*D*K) + trace (D*D*K*D) + trace (D*D*K*K) + trace (D*K*D*D) +
    trace (D*K*D*K) + trace (D*K*K*D) + trace (D*K*K*K) + trace (K*D*D*D) + trace (K*D*D*K) +
    trace (K*D*K*D) + trace (K*D*K*K) + trace (K*K*D*D) + trace (K*K*D*K) + trace (K*K*K*D) +
    trace (K*K*K*K) := by
  simp only [pow_succ, pow_zero, Matrix.one_mul, Matrix.add_mul, Matrix.mul_add, trace_add]
  ring

/-- The generic Hamiltonian `D + R + Rᴴ`. -/
def Hm (V : ι → ℝ) (R : Matrix ι ι ℂ) : Matrix ι ι ℂ := diagonal (fun s => (V s : ℂ)) + (R + Rᴴ)

lemma trace_four (V : ι → ℝ) {R : Matrix ι ι ℂ} (hR : Hom deg 1 R) :
    trace (Hm V R ^ 4) = trace (diagonal (fun s => (V s : ℂ)) ^ 4) +
      4 * trace (diagonal (fun s => (V s : ℂ)) * diagonal (fun s => (V s : ℂ)) * (R + Rᴴ) * (R + Rᴴ)) +
      2 * trace (diagonal (fun s => (V s : ℂ)) * (R + Rᴴ) * diagonal (fun s => (V s : ℂ)) * (R + Rᴴ)) +
      4 * trace (R * R * Rᴴ * Rᴴ) + 2 * trace (R * Rᴴ * R * Rᴴ) := by
  set D := diagonal (fun s => (V s : ℂ))
  set L := Rᴴ
  set K := R + L
  have hL : Hom deg (-1) L := hR.conjTranspose
  have hD : Sg deg * D * Sg deg = D := Sg_conj_diag _
  have hK : Sg deg * K * Sg deg = -K := by
    have hK' : Hom deg 1 R ∧ Hom deg (-1) L := ⟨hR, hL⟩
    simp only [K, Matrix.mul_add, Matrix.add_mul, Sg_conj_odd hR (by decide),
      Sg_conj_odd hL (by decide), neg_add]
  have odd : ∀ A B C E : Matrix ι ι ℂ, trace (A * B * C * E) =
      trace ((Sg deg * A * Sg deg) * (Sg deg * B * Sg deg) * (Sg deg * C * Sg deg) *
        (Sg deg * E * Sg deg)) := trace_conj4
  have z1 : trace (D*D*D*K) = 0 := tr_neg_self (by
    have h := odd D D D K; rw [hD, hK] at h
    simpa [Matrix.mul_neg, Matrix.neg_mul, trace_neg] using h)
  have z2 : trace (D*D*K*D) = 0 := tr_neg_self (by
    have h := odd D D K D; rw [hD, hK] at h
    simpa [Matrix.mul_neg, Matrix.neg_mul, trace_neg] using h)
  have z3 : trace (D*K*D*D) = 0 := tr_neg_self (by
    have h := odd D K D D; rw [hD, hK] at h
    simpa [Matrix.mul_neg, Matrix.neg_mul, trace_neg] using h)
  have z4 : trace (K*D*D*D) = 0 := tr_neg_self (by
    have h := odd K D D D; rw [hD, hK] at h
    simpa [Matrix.mul_neg, Matrix.neg_mul, trace_neg] using h)
  have z5 : trace (D*K*K*K) = 0 := tr_neg_self (by
    have h := odd D K K K; rw [hD, hK] at h
    simpa [Matrix.mul_neg, Matrix.neg_mul, trace_neg] using h)
  have z6 : trace (K*D*K*K) = 0 := tr_neg_self (by
    have h := odd K D K K; rw [hD, hK] at h
    simpa [Matrix.mul_neg, Matrix.neg_mul, trace_neg] using h)
  have z7 : trace (K*K*D*K) = 0 := tr_neg_self (by
    have h := odd K K D K; rw [hD, hK] at h
    simpa [Matrix.mul_neg, Matrix.neg_mul, trace_neg] using h)
  have z8 : trace (K*K*K*D) = 0 := tr_neg_self (by
    have h := odd K K K D; rw [hD, hK] at h
    simpa [Matrix.mul_neg, Matrix.neg_mul, trace_neg] using h)
  have e1 : trace (D*K*K*D) = trace (D*D*K*K) := rot _ _ _ _
  have e2 : trace (K*K*D*D) = trace (D*D*K*K) := by rw [rot, rot]
  have e3 : trace (K*D*D*K) = trace (D*D*K*K) := by rw [rot, rot, rot]
  have e4 : trace (K*D*K*D) = trace (D*K*D*K) := rot _ _ _ _
  -- the K^4 part
  have hKK : trace (K*K*K*K) = 4 * trace (R * R * L * L) + 2 * trace (R * L * R * L) := by
    have := expand4 R L
    rw [show (R + L) ^ 4 = K*K*K*K by simp only [K]; noncomm_ring] at this
    rw [this]
    have y1 : trace (R*R*R*R) = 0 := (((hR.mul hR).mul hR).mul hR).trace_eq_zero (by norm_num)
    have y2 : trace (R*R*R*L) = 0 := (((hR.mul hR).mul hR).mul hL).trace_eq_zero (by norm_num)
    have y3 : trace (R*R*L*R) = 0 := (((hR.mul hR).mul hL).mul hR).trace_eq_zero (by norm_num)
    have y4 : trace (R*L*R*R) = 0 := (((hR.mul hL).mul hR).mul hR).trace_eq_zero (by norm_num)
    have y5 : trace (L*R*R*R) = 0 := (((hL.mul hR).mul hR).mul hR).trace_eq_zero (by norm_num)
    have y6 : trace (R*L*L*L) = 0 := (((hR.mul hL).mul hL).mul hL).trace_eq_zero (by norm_num)
    have y7 : trace (L*R*L*L) = 0 := (((hL.mul hR).mul hL).mul hL).trace_eq_zero (by norm_num)
    have y8 : trace (L*L*R*L) = 0 := (((hL.mul hL).mul hR).mul hL).trace_eq_zero (by norm_num)
    have y9 : trace (L*L*L*R) = 0 := (((hL.mul hL).mul hL).mul hR).trace_eq_zero (by norm_num)
    have y10 : trace (L*L*L*L) = 0 := (((hL.mul hL).mul hL).mul hL).trace_eq_zero (by norm_num)
    have f1 : trace (R*L*L*R) = trace (R*R*L*L) := rot _ _ _ _
    have f2 : trace (L*L*R*R) = trace (R*R*L*L) := by rw [rot, rot]
    have f3 : trace (L*R*R*L) = trace (R*R*L*L) := by rw [rot, rot, rot]
    have f4 : trace (L*R*L*R) = trace (R*L*R*L) := rot _ _ _ _
    rw [y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, f1, f2, f3, f4]
    ring
  have hH : Hm V R = D + K := rfl
  rw [hH, expand4, z1, z2, z3, z4, z5, z6, z7, z8, e1, e2, e3, e4, hKK]
  simp only [pow_succ, pow_zero, Matrix.one_mul]
  ring

lemma trace_diag_K_diag_K (a b : ι → ℂ) (K : Matrix ι ι ℂ) :
    trace (diagonal a * K * diagonal b * K) = ∑ s, ∑ t, a s * b t * (K s t * K t s) := by
  simp only [Matrix.trace, Matrix.diag]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [mul_diagonal, diagonal_mul]; ring

lemma KK_entry {R : Matrix ι ι ℂ} (hR : Hom deg 1 R) (s t : ι) :
    (R + Rᴴ) s t * (R + Rᴴ) t s =
      ((Complex.normSq (R s t) + Complex.normSq (R t s) : ℝ) : ℂ) := by
  have h0 : R s t * R t s = 0 := by
    by_contra h
    have h1 := hR s t (left_ne_zero_of_mul h)
    have h2 := hR t s (right_ne_zero_of_mul h)
    omega
  rw [Matrix.add_apply, Matrix.add_apply, conjTranspose_apply, conjTranspose_apply]
  simp only [Complex.star_def]
  have h1 : (starRingEnd ℂ) (R t s) * (starRingEnd ℂ) (R s t) = 0 := by
    rw [← map_mul, mul_comm, h0, map_zero]
  calc (R s t + (starRingEnd ℂ) (R t s)) * (R t s + (starRingEnd ℂ) (R s t))
      = R s t * R t s + R s t * (starRingEnd ℂ) (R s t) + R t s * (starRingEnd ℂ) (R t s) +
        (starRingEnd ℂ) (R t s) * (starRingEnd ℂ) (R s t) := by ring
    _ = _ := by rw [h0, h1, Complex.mul_conj, Complex.mul_conj]; push_cast; ring

/-- Uniqueness of the common lower neighbour of two distinct states. -/
def UQ (R : Matrix ι ι ℂ) : Prop :=
  ∀ t u s s', t ≠ u → R t s ≠ 0 → R u s ≠ 0 → R t s' ≠ 0 → R u s' ≠ 0 → s = s'

omit [DecidableEq ι] in
lemma normSq_sum_of_unique {a : ι → ℂ} (h : ∀ s s', a s ≠ 0 → a s' ≠ 0 → s = s') :
    Complex.normSq (∑ s, a s) = ∑ s, Complex.normSq (a s) := by
  by_cases hex : ∃ s, a s ≠ 0
  · obtain ⟨s0, hs0⟩ := hex
    have hz : ∀ s, s ≠ s0 → a s = 0 := fun s hs => by
      by_contra hc; exact hs (h s s0 hc hs0)
    rw [Finset.sum_eq_single s0 (fun s _ hs => hz s hs) (by simp),
      Finset.sum_eq_single s0 (fun s _ hs => by rw [hz s hs, map_zero]) (by simp)]
  · push Not at hex
    simp [hex]

omit [DecidableEq ι] in
lemma trace_RL_RL (R : Matrix ι ι ℂ) :
    trace (R * Rᴴ * R * Rᴴ) = ∑ t, ∑ u, ((Complex.normSq ((R * Rᴴ) t u) : ℝ) : ℂ) := by
  have hX : (R * Rᴴ)ᴴ = R * Rᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
  rw [Matrix.mul_assoc (R * Rᴴ)]
  set X := R * Rᴴ
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun u _ => ?_
  have h := congrFun (congrFun hX u) t
  rw [conjTranspose_apply] at h
  rw [← h, Complex.star_def, Complex.mul_conj]

omit [DecidableEq ι] in
lemma RL_normSq_eq {R R' : Matrix ι ι ℂ}
    (hn : ∀ s t, Complex.normSq (R' s t) = Complex.normSq (R s t)) (hU : UQ R) (t u : ι) :
    Complex.normSq ((R' * R'ᴴ) t u) = Complex.normSq ((R * Rᴴ) t u) := by
  have hz : ∀ s t, R' s t ≠ 0 ↔ R s t ≠ 0 := by
    intro s t; rw [ne_eq, ne_eq, ← Complex.normSq_eq_zero, hn, Complex.normSq_eq_zero]
  simp only [Matrix.mul_apply, conjTranspose_apply]
  by_cases htu : t = u
  · subst htu
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.mul_conj, hn]
  · have key : ∀ Q : Matrix ι ι ℂ, UQ Q → Complex.normSq (∑ s, Q t s * star (Q u s)) =
        ∑ s, Complex.normSq (Q t s) * Complex.normSq (Q u s) := by
      intro Q hQ
      rw [normSq_sum_of_unique]
      · simp [Complex.normSq_mul, Complex.normSq_conj]
      · intro s s' h1 h2
        exact hQ t u s s' htu (left_ne_zero_of_mul h1) (by intro h; apply h1; simp [h])
          (left_ne_zero_of_mul h2) (by intro h; apply h2; simp [h])
    have hU' : UQ R' := by
      intro t u s s' h a b c d
      exact hU t u s s' h ((hz _ _).1 a) ((hz _ _).1 b) ((hz _ _).1 c) ((hz _ _).1 d)
    rw [key R' hU', key R hU]
    simp only [hn]

/-- **Generic fourth-moment comparison.** For `H = D + R + Rᴴ` and `H' = D + R' + R'ᴴ` with the
same real diagonal `D`, raising parts `R, R'` of degree `+1`, equal entry moduli, and the
common-lower-neighbour uniqueness `UQ R`:
`Tr H'^4 − Tr H^4 = 4 (Tr R'²R'ᴴ² − Tr R²Rᴴ²)`. -/
theorem trace_four_diff (V : ι → ℝ) {R R' : Matrix ι ι ℂ} (hR : Hom deg 1 R)
    (hR' : Hom deg 1 R') (hn : ∀ s t, Complex.normSq (R' s t) = Complex.normSq (R s t))
    (hU : UQ R) :
    trace (Hm V R' ^ 4) - trace (Hm V R ^ 4) =
      4 * (trace (R' * R' * R'ᴴ * R'ᴴ) - trace (R * R * Rᴴ * Rᴴ)) := by
  rw [trace_four V hR', trace_four V hR]
  set D := diagonal (fun s => (V s : ℂ))
  have e : ∀ Q : Matrix ι ι ℂ, D * D * Q * Q =
      diagonal (fun s => (V s : ℂ) * V s) * Q * diagonal (fun _ => 1) * Q := by
    intro Q; rw [diagonal_one, Matrix.mul_one, diagonal_mul_diagonal]
  have a1 : trace (D * D * (R' + R'ᴴ) * (R' + R'ᴴ)) = trace (D * D * (R + Rᴴ) * (R + Rᴴ)) := by
    rw [e, e, trace_diag_K_diag_K, trace_diag_K_diag_K]
    simp only [KK_entry hR', KK_entry hR, hn]
  have a2 : trace (D * (R' + R'ᴴ) * D * (R' + R'ᴴ)) = trace (D * (R + Rᴴ) * D * (R + Rᴴ)) := by
    rw [trace_diag_K_diag_K, trace_diag_K_diag_K]
    simp only [KK_entry hR', KK_entry hR, hn]
  have a3 : trace (R' * R'ᴴ * R' * R'ᴴ) = trace (R * Rᴴ * R * Rᴴ) := by
    rw [trace_RL_RL, trace_RL_RL]; simp only [RL_normSq_eq hn hU]
  rw [a1, a2, a3]; ring

omit [DecidableEq ι] in
lemma trace_mul_conjTranspose_self (X : Matrix ι ι ℂ) :
    trace (X * Xᴴ) = ∑ v, ∑ s, ((Complex.normSq (X v s) : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, conjTranspose_apply]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun s _ => ?_
  rw [Complex.star_def, Complex.mul_conj]

end Generic


section Fib
open APEX.PXP
variable {n : ℕ}

/-- Number of excited sites. -/
def nexc (s : Cfg n) : ℕ := (univ.filter (fun j => s.1 j = true)).card

/-- `t = s + e_k`: a legal raising flip at site `k`. -/
def up (k : Fin n) (s t : Cfg n) : Prop := s.1 k = false ∧ t.1 = Function.update s.1 k true

instance (k : Fin n) (s t : Cfg n) : Decidable (up k s t) := by unfold up; infer_instance

/-- Jordan–Wigner string length: number of excited sites to the right of `k`. -/
def cnt (k : Fin n) (s : Cfg n) : ℕ := (univ.filter (fun i => k < i ∧ s.1 i = true)).card

/-- Site-resolved raising operator `⟨s+e_k|R_k|s⟩ = J_k ω^{Σ_{j>k} s_j}`. -/
def Rs (ω : ℂ) (J : Fin n → ℝ) (k : Fin n) : Matrix (Cfg n) (Cfg n) ℂ :=
  Matrix.of fun t s => if up k s t then (J k : ℂ) * ω ^ cnt k s else 0

/-- The raising part `R = Σ_k R_k`. -/
def Rw (ω : ℂ) (J : Fin n → ℝ) : Matrix (Cfg n) (Cfg n) ℂ := ∑ k, Rs ω J k

/-- `H_{n,φ}` with `ω = e^{iφ}`: arbitrary real diagonal `V`, raising part `Rw ω J`, lowering part
its adjoint. -/
def Hphi (ω : ℂ) (J : Fin n → ℝ) (V : Cfg n → ℝ) : Matrix (Cfg n) (Cfg n) ℂ := Hm V (Rw ω J)

lemma legal_of_le {t v : Fin n → Bool} (h : ∀ m, t m = true → v m = true) (hv : Legal v) :
    Legal t := by
  intro i hi ⟨h1, h2⟩
  exact hv i hi ⟨h i h1, h _ h2⟩

lemma up_nexc {k : Fin n} {s t : Cfg n} (h : up k s t) : nexc t = nexc s + 1 := by
  unfold nexc
  have e : univ.filter (fun j => t.1 j = true) = insert k (univ.filter (fun j => s.1 j = true)) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_insert, h.2]
    by_cases hj : j = k
    · subst hj; simp
    · simp [hj]
  rw [e, card_insert_of_notMem (by simp [h.1])]

lemma up_site_unique {k k' : Fin n} {s t : Cfg n} (h : up k s t) (h' : up k' s t) : k = k' := by
  by_contra hne
  have := congrFun h.2 k'
  rw [Function.update_of_ne (Ne.symm hne), h'.2, Function.update_self] at this
  exact absurd (this.trans h'.1) (by simp)

lemma up_target_unique {k : Fin n} {s t t' : Cfg n} (h : up k s t) (h' : up k s t') : t = t' :=
  Subtype.ext (h.2.trans h'.2.symm)

lemma up_source_unique {k : Fin n} {s s' t : Cfg n} (h : up k s t) (h' : up k s' t) : s = s' := by
  apply Subtype.ext; funext m
  by_cases hm : m = k
  · subst hm; rw [h.1, h'.1]
  · have a := congrFun h.2 m
    have b := congrFun h'.2 m
    rw [Function.update_of_ne hm] at a b
    rw [← a, ← b]

lemma Rw_apply_of_up (ω : ℂ) (J : Fin n → ℝ) {k : Fin n} {s t : Cfg n} (h : up k s t) :
    Rw ω J t s = (J k : ℂ) * ω ^ cnt k s := by
  rw [Rw, Matrix.sum_apply, Finset.sum_eq_single k]
  · simp [Rs, h]
  · intro k' _ hk'
    simp only [Rs, Matrix.of_apply]
    split_ifs with h'
    · exact absurd (up_site_unique h' h) hk'
    · rfl
  · simp

lemma Rw_apply_of_not (ω : ℂ) (J : Fin n → ℝ) {s t : Cfg n} (h : ∀ k, ¬ up k s t) :
    Rw ω J t s = 0 := by
  rw [Rw, Matrix.sum_apply]
  exact Finset.sum_eq_zero fun k _ => by simp [Rs, h k]

lemma exists_up_of_ne {ω : ℂ} {J : Fin n → ℝ} {s t : Cfg n} (h : Rw ω J t s ≠ 0) :
    ∃ k, up k s t := by
  by_contra hc; push Not at hc; exact h (Rw_apply_of_not ω J hc)

lemma hom_Rw (ω : ℂ) (J : Fin n → ℝ) : Hom nexc 1 (Rw ω J) := by
  intro t s h
  obtain ⟨k, hk⟩ := exists_up_of_ne h
  rw [up_nexc hk]; push_cast; ring

lemma normSq_Rw {ω : ℂ} (hω : Complex.normSq ω = 1) (J : Fin n → ℝ) (t s : Cfg n) :
    Complex.normSq (Rw ω J t s) = Complex.normSq (Rw 1 J t s) := by
  by_cases h : ∃ k, up k s t
  · obtain ⟨k, hk⟩ := h
    rw [Rw_apply_of_up ω J hk, Rw_apply_of_up 1 J hk]
    simp [Complex.normSq_mul, map_pow, hω]
  · push Not at h
    rw [Rw_apply_of_not ω J h, Rw_apply_of_not 1 J h]

lemma UQ_Rw (ω : ℂ) (J : Fin n → ℝ) : UQ (Rw ω J) := by
  intro t u s s' htu h1 h2 h3 h4
  obtain ⟨i, hi⟩ := exists_up_of_ne h1
  obtain ⟨j, hj⟩ := exists_up_of_ne h2
  obtain ⟨i', hi'⟩ := exists_up_of_ne h3
  obtain ⟨j', hj'⟩ := exists_up_of_ne h4
  by_cases hii : i = i'
  · subst hii; exact up_source_unique hi hi'
  · exfalso
    apply htu
    have tii' : t.1 i' = true := by rw [hi'.2, Function.update_self]
    have sii' : s.1 i' = true := by
      have := congrFun hi.2 i'
      rw [Function.update_of_ne (Ne.symm hii)] at this
      rw [← this, tii']
    have ui' : u.1 i' = true := by
      rw [hj.2]
      by_cases hj1 : i' = j
      · subst hj1; simp
      · rw [Function.update_of_ne hj1, sii']
    have hjj : j' = i' := by
      by_contra hc
      have := congrFun hj'.2 i'
      rw [Function.update_of_ne (Ne.symm hc), ui', hi'.1] at this
      exact absurd this (by simp)
    subst hjj
    exact Subtype.ext (hi'.2.trans hj'.2.symm)

/-- `v = s + e_i + e_j` with `i ≠ j`. -/
def PairUp (i j : Fin n) (s v : Cfg n) : Prop :=
  i ≠ j ∧ s.1 i = false ∧ s.1 j = false ∧
    v.1 = Function.update (Function.update s.1 i true) j true

instance (i j : Fin n) (s v : Cfg n) : Decidable (PairUp i j s v) := by
  unfold PairUp; infer_instance

lemma cnt_of_up {i j : Fin n} {s t : Cfg n} (h : up i s t) :
    cnt j t = cnt j s + if j < i then 1 else 0 := by
  unfold cnt
  split_ifs with hji
  · have e : univ.filter (fun m => j < m ∧ t.1 m = true) =
        insert i (univ.filter (fun m => j < m ∧ s.1 m = true)) := by
      ext m
      simp only [mem_filter, mem_univ, true_and, mem_insert, h.2]
      by_cases hm : m = i
      · subst hm; simp [hji]
      · simp [hm]
    rw [e, card_insert_of_notMem (by simp [h.1])]
  · rw [add_zero]
    congr 1
    ext m
    simp only [mem_filter, mem_univ, true_and, h.2]
    by_cases hm : m = i
    · subst hm; simp [hji, h.1]
    · simp [Function.update_of_ne hm]

lemma prod_apply (ω : ℂ) (J : Fin n → ℝ) (i j : Fin n) (v s : Cfg n) :
    (Rs ω J j * Rs ω J i) v s = if PairUp i j s v then
      (J j : ℂ) * J i * ω ^ (cnt i s + cnt j s + if j < i then 1 else 0) else 0 := by
  rw [Matrix.mul_apply]
  by_cases hP : PairUp i j s v
  · rw [if_pos hP]
    obtain ⟨hij, hsi, hsj, hv⟩ := hP
    have hleg : Legal (Function.update s.1 i true) := legal_of_le (v := v.1) (fun m hm => by
        rw [hv]
        by_cases hmj : m = j
        · subst hmj; simp
        · rw [Function.update_of_ne hmj]; exact hm) v.2
    set t0 : Cfg n := ⟨Function.update s.1 i true, hleg⟩
    have h1 : up i s t0 := ⟨hsi, rfl⟩
    have h2 : up j t0 v := ⟨by simp [t0, Function.update_of_ne (Ne.symm hij), hsj], hv⟩
    rw [Finset.sum_eq_single t0]
    · simp only [Rs, Matrix.of_apply, h1, h2, if_true, cnt_of_up h1]
      simp only [pow_add]; ring
    · intro t _ ht
      simp only [Rs, Matrix.of_apply]
      split_ifs with a b
      · exact absurd (up_target_unique b h1) ht
      · simp
      · simp
      · simp
    · simp
  · rw [if_neg hP]
    refine Finset.sum_eq_zero fun t _ => ?_
    simp only [Rs, Matrix.of_apply]
    split_ifs with a b
    · exfalso
      apply hP
      have hti : t.1 i = true := by rw [b.2, Function.update_self]
      have hij : i ≠ j := by
        intro e; subst e; rw [a.1] at hti; exact absurd hti (by simp)
      refine ⟨hij, b.1, ?_, ?_⟩
      · have := congrFun b.2 j
        rw [Function.update_of_ne (Ne.symm hij)] at this
        rw [← this, a.1]
      · rw [a.2, b.2]
    · simp
    · simp
    · simp

/-- The ordered-pair operator `M = Σ_{i<j} R_j R_i`. -/
def Mw (ω : ℂ) (J : Fin n → ℝ) : Matrix (Cfg n) (Cfg n) ℂ :=
  ∑ i, ∑ j, if i < j then Rs ω J j * Rs ω J i else 0

lemma Rs_sq (ω : ℂ) (J : Fin n → ℝ) (i : Fin n) : Rs ω J i * Rs ω J i = 0 := by
  ext v s; rw [prod_apply, Matrix.zero_apply, if_neg (fun h => h.1 rfl)]

lemma pairUp_comm {i j : Fin n} {s v : Cfg n} : PairUp j i s v ↔ PairUp i j s v := by
  unfold PairUp
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨Ne.symm h1, h3, h2, by rw [h4, Function.update_comm h1]⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨Ne.symm h1, h3, h2, by rw [h4, Function.update_comm h1]⟩

/-- **Commutation relation** `R_i R_j = ω R_j R_i` for `i < j` (the flux through a square). -/
lemma Rs_comm (ω : ℂ) (J : Fin n → ℝ) {i j : Fin n} (hij : i < j) :
    Rs ω J i * Rs ω J j = ω • (Rs ω J j * Rs ω J i) := by
  ext v s
  rw [Matrix.smul_apply, prod_apply, prod_apply]
  by_cases h : PairUp i j s v
  · rw [if_pos (pairUp_comm.2 h), if_pos h]
    simp only [hij, if_true, not_lt.2 hij.le, if_false, smul_eq_mul]
    ring
  · rw [if_neg (mt pairUp_comm.1 h), if_neg h, smul_zero]

/-- `R² = (1 + ω) M`. -/
lemma Rw_sq (ω : ℂ) (J : Fin n → ℝ) : Rw ω J * Rw ω J = (1 + ω) • Mw ω J := by
  have key : ∀ i j, Rs ω J i * Rs ω J j =
      (if i < j then ω • (Rs ω J j * Rs ω J i) else 0) +
        (if j < i then Rs ω J i * Rs ω J j else 0) := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [h, not_lt.2 h.le, Rs_comm ω J h]
    · subst h; simp [Rs_sq]
    · simp [h, not_lt.2 h.le]
  rw [Rw, Finset.sum_mul_sum]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => key i j]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => if j < i then Rs ω J i * Rs ω J j else 0)]
  rw [add_smul, one_smul, Mw, Finset.smul_sum, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

lemma trace_RRLL (ω : ℂ) (J : Fin n → ℝ) :
    trace (Rw ω J * Rw ω J * (Rw ω J)ᴴ * (Rw ω J)ᴴ) =
      ((Complex.normSq (1 + ω) : ℝ) : ℂ) * ∑ v, ∑ s, ((Complex.normSq (Mw ω J v s) : ℝ) : ℂ) := by
  have e : Rw ω J * Rw ω J * (Rw ω J)ᴴ * (Rw ω J)ᴴ = (Rw ω J * Rw ω J) * (Rw ω J * Rw ω J)ᴴ := by
    rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
  rw [e, Rw_sq, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul, trace_smul,
    trace_mul_conjTranspose_self, smul_eq_mul, smul_eq_mul, ← mul_assoc, Complex.star_def,
    Complex.mul_conj]

lemma pairUp_diff {i j : Fin n} {s v : Cfg n} (h : PairUp i j s v) (m : Fin n) :
    s.1 m ≠ v.1 m ↔ (m = i ∨ m = j) := by
  obtain ⟨hij, hsi, hsj, hv⟩ := h
  rw [hv]
  by_cases hmj : m = j
  · subst hmj; simp [hsj]
  · rw [Function.update_of_ne hmj]
    by_cases hmi : m = i
    · subst hmi; simp [hsi]
    · rw [Function.update_of_ne hmi]; simp [hmi, hmj]

lemma pair_unique {i j i' j' : Fin n} {s v : Cfg n} (h : PairUp i j s v) (h' : PairUp i' j' s v)
    (hij : i < j) (hij' : i' < j') : i = i' ∧ j = j' := by
  have a := (pairUp_diff h' i).1 ((pairUp_diff h i).2 (Or.inl rfl))
  have b := (pairUp_diff h' j).1 ((pairUp_diff h j).2 (Or.inr rfl))
  have c := (pairUp_diff h i').1 ((pairUp_diff h' i').2 (Or.inl rfl))
  have d := (pairUp_diff h j').1 ((pairUp_diff h' j').2 (Or.inr rfl))
  simp only [Fin.ext_iff, Fin.lt_def] at a b c d hij hij' ⊢
  omega

lemma Mw_apply (ω : ℂ) (J : Fin n → ℝ) (v s : Cfg n) :
    Mw ω J v s = ∑ i, ∑ j, if i < j ∧ PairUp i j s v then
      (J j : ℂ) * J i * ω ^ (cnt i s + cnt j s) else 0 := by
  simp only [Mw, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i < j
  · rw [if_pos hij, prod_apply]
    simp [hij, not_lt.2 hij.le]
  · simp [hij]

lemma normSq_Mw {ω : ℂ} (hω : Complex.normSq ω = 1) (J : Fin n → ℝ) (v s : Cfg n) :
    Complex.normSq (Mw ω J v s) =
      ∑ i, ∑ j, if i < j ∧ PairUp i j s v then J i ^ 2 * J j ^ 2 else 0 := by
  rw [Mw_apply, ← Fintype.sum_prod_type' (f := fun i j => if i < j ∧ PairUp i j s v then
      (J j : ℂ) * J i * ω ^ (cnt i s + cnt j s) else 0),
    ← Fintype.sum_prod_type' (f := fun i j => if i < j ∧ PairUp i j s v then
      J i ^ 2 * J j ^ 2 else 0)]
  rw [normSq_sum_of_unique]
  · refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs
    · simp [Complex.normSq_mul, map_pow, hω, Complex.normSq_ofReal]; ring
    · simp
  · intro p q hp hq
    have hp' : p.1 < p.2 ∧ PairUp p.1 p.2 s v := by by_contra hc; exact hp (by simp [hc])
    have hq' : q.1 < q.2 ∧ PairUp q.1 q.2 s v := by by_contra hc; exact hq (by simp [hc])
    obtain ⟨e1, e2⟩ := pair_unique hp'.2 hq'.2 hp'.1 hq'.1
    exact Prod.ext e1 e2

lemma sum_pairUp (i j : Fin n) (v : Cfg n) (c : ℝ) :
    (∑ s, if PairUp i j s v then c else 0) =
      if i ≠ j ∧ v.1 i = true ∧ v.1 j = true then c else 0 := by
  by_cases hc : i ≠ j ∧ v.1 i = true ∧ v.1 j = true
  · obtain ⟨hij, hvi, hvj⟩ := hc
    rw [if_pos ⟨hij, hvi, hvj⟩]
    have hleg : Legal (Function.update (Function.update v.1 i false) j false) :=
      legal_of_le (v := v.1) (fun m hm => by
        by_cases hmj : m = j
        · subst hmj; simp at hm
        · rw [Function.update_of_ne hmj] at hm
          by_cases hmi : m = i
          · subst hmi; simp at hm
          · rwa [Function.update_of_ne hmi] at hm) v.2
    set s0 : Cfg n := ⟨_, hleg⟩
    have hs0 : PairUp i j s0 v := by
      refine ⟨hij, by simp [s0, Function.update_of_ne hij], by simp [s0], ?_⟩
      funext m
      by_cases hmj : m = j
      · subst hmj; simp [hvj]
      · rw [Function.update_of_ne hmj]
        by_cases hmi : m = i
        · subst hmi; simp [hvi]
        · rw [Function.update_of_ne hmi]; simp [s0, Function.update_of_ne hmi,
            Function.update_of_ne hmj]
    rw [Finset.sum_eq_single s0]
    · rw [if_pos hs0]
    · intro s _ hs
      rw [if_neg]
      intro hP
      apply hs
      apply Subtype.ext; funext m
      have := (pairUp_diff hP m)
      have := (pairUp_diff hs0 m)
      by_cases hm : m = i ∨ m = j
      · rcases hm with rfl | rfl
        · rw [hP.2.1, hs0.2.1]
        · rw [hP.2.2.1, hs0.2.2.1]
      · have a : s.1 m = v.1 m := by by_contra h; exact hm ((pairUp_diff hP m).1 h)
        have b : s0.1 m = v.1 m := by by_contra h; exact hm ((pairUp_diff hs0 m).1 h)
        rw [a, b]
    · simp
  · rw [if_neg hc]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [if_neg]
    intro hP
    apply hc
    refine ⟨hP.1, ?_, ?_⟩
    · rw [hP.2.2.2, Function.update_of_ne hP.1, Function.update_self]
    · rw [hP.2.2.2, Function.update_self]

/-- The weighted square count `Σ_{v ∈ 𝒞ₙ} Σ_{i<j, v_i = v_j = 1} w_i w_j`. -/
def Eflux (n : ℕ) (w : Fin n → ℝ) : ℝ :=
  ∑ v : Cfg n, ∑ i, ∑ j, if i < j ∧ v.1 i = true ∧ v.1 j = true then w i * w j else 0

lemma sum_normSq_Mw {ω : ℂ} (hω : Complex.normSq ω = 1) (J : Fin n → ℝ) :
    ∑ v, ∑ s, Complex.normSq (Mw ω J v s) = Eflux n (fun i => J i ^ 2) := by
  simp only [normSq_Mw hω, Eflux]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i < j
  · simp only [hij, true_and]
    rw [sum_pairUp]
    simp [hij.ne]
  · simp [hij]

lemma trace_RRLL_eq {ω : ℂ} (hω : Complex.normSq ω = 1) (J : Fin n → ℝ) :
    trace (Rw ω J * Rw ω J * (Rw ω J)ᴴ * (Rw ω J)ᴴ) =
      ((Complex.normSq (1 + ω) : ℝ) : ℂ) * (Eflux n (fun i => J i ^ 2) : ℂ) := by
  rw [trace_RRLL, ← sum_normSq_Mw hω J]
  push_cast; rfl

/-- **Flux identity** for unit `ω`: `Tr H_ω⁴ − Tr H_1⁴ = 8 (Re ω − 1) E`, where
`E = Σ_{v ∈ 𝒞ₙ} Σ_{i<j, v_i=v_j=1} J_i² J_j²`, for every real diagonal `V`. -/
theorem flux_trace_omega {ω : ℂ} (hω : Complex.normSq ω = 1) (J : Fin n → ℝ) (V : Cfg n → ℝ) :
    trace (Hphi ω J V ^ 4) - trace (Hphi 1 J V ^ 4) =
      8 * ((ω.re : ℂ) - 1) * (Eflux n (fun i => J i ^ 2) : ℂ) := by
  have h := trace_four_diff (deg := nexc) V (hom_Rw 1 J) (hom_Rw ω J) (normSq_Rw hω J) (UQ_Rw 1 J)
  simp only [Hphi]
  rw [h, trace_RRLL_eq hω, trace_RRLL_eq (by simp) J]
  have e1 : Complex.normSq (1 + ω) = 2 + 2 * ω.re := by
    rw [Complex.normSq_apply] at hω ⊢
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im]
    linear_combination hω
  have e2 : Complex.normSq (1 + 1 : ℂ) = 4 := by norm_num [Complex.normSq_apply]
  rw [e1, e2]; push_cast; ring

end Fib




section Count
open APEX.PXP

variable (wp : ℕ → ℝ)

/-- First elementary symmetric weight of the excited sites (site `i` carries `wp (i+1)`). -/
def E1 {m : ℕ} (x : Fin m → Bool) : ℝ := ∑ i, if x i = true then wp (i.val + 1) else 0

/-- Second elementary symmetric weight of the excited sites. -/
def E2 {m : ℕ} (x : Fin m → Bool) : ℝ :=
  ∑ i, ∑ j, if i < j ∧ x i = true ∧ x j = true then wp (i.val + 1) * wp (j.val + 1) else 0

/-- Legal-configuration sum. -/
def LS (m : ℕ) (F : (Fin m → Bool) → ℝ) : ℝ := ∑ x : Fin m → Bool, if Legal x then F x else 0

lemma snoc_apply' {m : ℕ} (x : Fin m → Bool) (b : Bool) (k : ℕ) (hk : k < m + 1) :
    (Fin.snoc x b : Fin (m + 1) → Bool) ⟨k, hk⟩ = if h : k < m then x ⟨k, h⟩ else b := by
  simp [Fin.snoc]

lemma legal_snoc_false {m : ℕ} (x : Fin m → Bool) :
    Legal (Fin.snoc x false : Fin (m + 1) → Bool) ↔ Legal x := by
  constructor
  · intro h i hi ⟨h1, h2⟩
    have := h ⟨i.val, by omega⟩ (show i.val + 1 < m + 1 by omega)
    rw [snoc_apply', snoc_apply', dif_pos i.2, dif_pos hi] at this
    exact this ⟨h1, h2⟩
  · intro h i hi ⟨h1, h2⟩
    rw [snoc_apply'] at h1 h2
    by_cases a : i.val + 1 < m
    · rw [dif_pos (show i.val < m by omega)] at h1
      rw [dif_pos a] at h2
      exact h ⟨i.val, by omega⟩ a ⟨h1, h2⟩
    · rw [dif_neg a] at h2; exact absurd h2 (by simp)

lemma legal_snoc_true {m : ℕ} (x : Fin (m + 1) → Bool) :
    Legal (Fin.snoc x true : Fin (m + 2) → Bool) ↔ Legal x ∧ x (Fin.last m) = false := by
  constructor
  · intro h
    refine ⟨fun i hi ⟨h1, h2⟩ => ?_, ?_⟩
    · have := h ⟨i.val, by omega⟩ (show i.val + 1 < m + 2 by omega)
      rw [snoc_apply', snoc_apply', dif_pos i.2, dif_pos hi] at this
      exact this ⟨h1, h2⟩
    · have := h ⟨m, by omega⟩ (show m + 1 < m + 2 by omega)
      rw [snoc_apply', snoc_apply', dif_pos (show m < m + 1 by omega),
        dif_neg (show ¬ m + 1 < m + 1 by omega)] at this
      cases hx : x (Fin.last m)
      · rfl
      · exact absurd ⟨hx, rfl⟩ this
  · rintro ⟨h, hl⟩ i hi ⟨h1, h2⟩
    rw [snoc_apply'] at h1 h2
    by_cases a : i.val + 1 < m + 1
    · rw [dif_pos (show i.val < m + 1 by omega)] at h1
      rw [dif_pos a] at h2
      exact h ⟨i.val, by omega⟩ a ⟨h1, h2⟩
    · rw [dif_pos (show i.val < m + 1 by omega)] at h1
      have : (⟨i.val, by omega⟩ : Fin (m + 1)) = Fin.last m := by ext; simp; omega
      rw [this, hl] at h1; exact absurd h1 (by simp)

lemma sum_snoc' {m : ℕ} (f : (Fin (m + 1) → Bool) → ℝ) :
    ∑ x : Fin (m + 1) → Bool, f x =
      ∑ y : Fin m → Bool, f (Fin.snoc y false) + ∑ y : Fin m → Bool, f (Fin.snoc y true) := by
  rw [APEX.PXP.sum_snoc]
  simp [Fintype.sum_bool, add_comm]

/-- **Two-site transfer decomposition** of legal sums. -/
lemma LS_two (n : ℕ) (F : (Fin (n + 2) → Bool) → ℝ) :
    LS (n + 2) F = LS (n + 1) (fun y => F (Fin.snoc y false)) +
      LS n (fun z => F (Fin.snoc (Fin.snoc z false : Fin (n + 1) → Bool) true)) := by
  unfold LS
  rw [sum_snoc']
  congr 1
  · refine Finset.sum_congr rfl fun y _ => ?_
    simp only [legal_snoc_false]
  · rw [sum_snoc']
    have h0 : ∀ z : Fin n → Bool, ¬ Legal (Fin.snoc (Fin.snoc z true : Fin (n + 1) → Bool) true :
        Fin (n + 2) → Bool) := by
      intro z h
      have := ((legal_snoc_true _).1 h).2
      simp [Fin.snoc_last] at this
    rw [Finset.sum_eq_zero (s := Finset.univ) (fun z _ => if_neg (h0 z)), add_zero]
    refine Finset.sum_congr rfl fun z _ => ?_
    have : Legal (Fin.snoc (Fin.snoc z false : Fin (n + 1) → Bool) true : Fin (n + 2) → Bool) ↔
        Legal z := by
      rw [legal_snoc_true, legal_snoc_false]; simp [Fin.snoc_last]
    simp only [this]

lemma E1_snoc {m : ℕ} (x : Fin m → Bool) (b : Bool) :
    E1 wp (Fin.snoc x b : Fin (m + 1) → Bool) = E1 wp x + if b = true then wp (m + 1) else 0 := by
  unfold E1
  rw [Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

lemma E2_snoc {m : ℕ} (x : Fin m → Bool) (b : Bool) :
    E2 wp (Fin.snoc x b : Fin (m + 1) → Bool) =
      E2 wp x + if b = true then wp (m + 1) * E1 wp x else 0 := by
  unfold E2 E1
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.castSucc_lt_castSucc_iff,
    Fin.castSucc_lt_last, lt_irrefl, Fin.coe_castSucc, Fin.val_last, true_and, false_and,
    if_false, add_zero, not_lt.2 (Fin.castSucc_lt_last _).le]
  simp only [Finset.sum_add_distrib, Finset.sum_const_zero, add_zero]
  congr 1
  cases b
  · simp
  · simp only [if_true, and_true, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring

/-- `Z m = |𝒞_m|`, `L m = Σ e₁`, `E m = Σ e₂` over legal words. -/
def Zc (m : ℕ) : ℝ := LS m (fun _ => 1)
def Lc (m : ℕ) : ℝ := LS m (E1 wp)
def Ec (m : ℕ) : ℝ := LS m (E2 wp)

lemma LS_add {m : ℕ} (F G : (Fin m → Bool) → ℝ) : LS m (fun x => F x + G x) = LS m F + LS m G := by
  unfold LS; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_; split_ifs <;> simp

lemma LS_mul {m : ℕ} (c : ℝ) (F : (Fin m → Bool) → ℝ) : LS m (fun x => c * F x) = c * LS m F := by
  unfold LS; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_; split_ifs <;> simp

lemma Zc_succ_succ (n : ℕ) : Zc (n + 2) = Zc (n + 1) + Zc n := by
  unfold Zc; rw [LS_two]

lemma Lc_succ_succ (n : ℕ) : Lc wp (n + 2) = Lc wp (n + 1) + Lc wp n + wp (n + 2) * Zc n := by
  unfold Lc Zc; rw [LS_two]
  simp only [E1_snoc, if_true, Bool.false_eq_true, if_false, add_zero]
  rw [LS_add, show (fun _ : Fin n → Bool => wp (n + 1 + 1)) = fun _ => wp (n + 2) * 1 from
    funext fun _ => by ring, LS_mul]
  have e : (fun y : Fin (n + 1) → Bool => E1 wp y) = E1 wp := rfl
  rw [e]; ring

lemma Ec_succ_succ (n : ℕ) : Ec wp (n + 2) = Ec wp (n + 1) + Ec wp n + wp (n + 2) * Lc wp n := by
  unfold Ec Lc; rw [LS_two]
  simp only [E2_snoc, E1_snoc, if_true, Bool.false_eq_true, if_false, add_zero]
  rw [LS_add, LS_mul]
  have e : (fun y : Fin (n + 1) → Bool => E2 wp y) = E2 wp := rfl
  rw [e]; ring

lemma legal_le_one {m : ℕ} (hm : m ≤ 1) (x : Fin m → Bool) : Legal x :=
  fun i hi => absurd hi (by omega)

lemma LS_one (F : (Fin 1 → Bool) → ℝ) :
    LS 1 F = ∑ y : Fin 0 → Bool, F (Fin.snoc y false) + ∑ y : Fin 0 → Bool, F (Fin.snoc y true) := by
  unfold LS
  rw [sum_snoc']
  simp only [if_pos (legal_le_one le_rfl _)]

lemma Zc_zero : Zc 0 = 1 := by
  unfold Zc LS
  rw [Fintype.sum_unique, if_pos (legal_le_one (by omega) _)]

lemma Zc_one : Zc 1 = 2 := by
  unfold Zc; rw [LS_one]; simp [Fintype.sum_unique]; norm_num

lemma E1_zero (y : Fin 0 → Bool) : E1 wp y = 0 := by simp [E1]
lemma E2_zero (y : Fin 0 → Bool) : E2 wp y = 0 := by simp [E2]

lemma Lc_zero : Lc wp 0 = 0 := by
  unfold Lc LS; rw [Fintype.sum_unique, E1_zero]; simp

lemma Lc_one : Lc wp 1 = wp 1 := by
  unfold Lc; rw [LS_one]; simp [E1_snoc, E1_zero, Fintype.sum_unique]

lemma Ec_zero : Ec wp 0 = 0 := by
  unfold Ec LS; rw [Fintype.sum_unique, E2_zero]; simp

lemma Ec_one : Ec wp 1 = 0 := by
  unfold Ec; rw [LS_one]; simp [E2_snoc, E2_zero, E1_zero, Fintype.sum_unique]

/-- The paper's recursion: `R₁ = R₂ = 0`, `R_j = R_{j−1} + R_{j−2} + w_{j−2} F_{j−2}`. -/
def Rrec : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | j + 3 => Rrec (j + 2) + Rrec (j + 1) + wp (j + 1) * Nat.fib (j + 1)

lemma Rrec_succ3 (j : ℕ) :
    Rrec wp (j + 3) = Rrec wp (j + 2) + Rrec wp (j + 1) + wp (j + 1) * Nat.fib (j + 1) := rfl

/-- The paper's certificate `S_n = Σ_{j=3}^n w_j F_{n−j+1} R_j`. -/
def Scert (n : ℕ) : ℝ := ∑ j ∈ Finset.Icc 3 n, wp j * Nat.fib (n - j + 1) * Rrec wp j

/-- Same sum over `0 ≤ j ≤ n` (the extra terms vanish). -/
def Sr (n : ℕ) : ℝ := ∑ j ∈ Finset.range (n + 1), wp j * Nat.fib (n + 1 - j) * Rrec wp j

lemma Scert_eq_Sr (n : ℕ) : Scert wp n = Sr wp n := by
  unfold Scert Sr
  refine (Finset.sum_subset (s₂ := Finset.range (n + 1)) (fun j hj => ?_) (fun j hj hj' => ?_)).trans ?_
  · rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
  · rw [Finset.mem_range] at hj; rw [Finset.mem_Icc] at hj'
    have : j < 3 := by omega
    interval_cases j <;> simp [Rrec]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [show n - j + 1 = n + 1 - j by omega]

lemma Sr_succ_succ (n : ℕ) : Sr wp (n + 2) = Sr wp (n + 1) + Sr wp n + wp (n + 2) * Rrec wp (n + 2) := by
  unfold Sr
  rw [Finset.sum_range_succ, show n + 2 + 1 - (n + 2) = 1 by omega]
  have h1 : ∀ j ∈ Finset.range (n + 2), wp j * (Nat.fib (n + 2 + 1 - j) : ℝ) * Rrec wp j =
      wp j * Nat.fib (n + 1 + 1 - j) * Rrec wp j + wp j * Nat.fib (n + 1 - j) * Rrec wp j := by
    intro j hj
    simp only [Finset.mem_range] at hj
    rw [show n + 2 + 1 - j = (n + 1 - j) + 2 by omega, Nat.fib_add_two,
      show n + 1 + 1 - j = (n + 1 - j) + 1 by omega]
    push_cast; ring
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib,
    Finset.sum_range_succ (fun j => wp j * (Nat.fib (n + 1 - j) : ℝ) * Rrec wp j) (n + 1)]
  simp

lemma Zc_fib (n : ℕ) : Zc n = Nat.fib (n + 2) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => rw [Zc_zero]; simp
    | 1, _ => rw [Zc_one]; norm_num [Nat.fib_add_two]
    | k + 2, ih =>
      rw [Zc_succ_succ, ih (k + 1) (by omega), ih k (by omega),
        show k + 2 + 2 = (k + 2) + 2 from rfl, Nat.fib_add_two (n := k + 2)]
      push_cast; ring

lemma Lc_R (n : ℕ) : Lc wp n = Rrec wp (n + 2) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => rw [Lc_zero]; rfl
    | 1, _ => rw [Lc_one]; simp [Rrec]
    | k + 2, ih =>
      rw [Lc_succ_succ, ih (k + 1) (by omega), ih k (by omega), Zc_fib]
      show _ = Rrec wp (k + 1 + 3)
      conv_rhs => rw [Rrec_succ3]

lemma Ec_S (n : ℕ) : Ec wp n = Sr wp n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => rw [Ec_zero]; simp [Sr, Rrec]
    | 1, _ => rw [Ec_one]; simp [Sr, Finset.sum_range_succ, Rrec]
    | k + 2, ih =>
      rw [Ec_succ_succ, ih (k + 1) (by omega), ih k (by omega), Lc_R, Sr_succ_succ]

lemma sum_Cfg_eq_LS (n : ℕ) (g : (Fin n → Bool) → ℝ) : ∑ v : Cfg n, g v.1 = LS n g := by
  unfold LS
  rw [← Finset.sum_filter]
  exact (Finset.sum_subtype _ (fun x => by simp) g).symm

/-- **The O(n) certificate**: `E = S_n` (Zeckendorf/Fibonacci transfer). -/
theorem Eflux_eq_Scert (n : ℕ) : Eflux n (fun k => wp (k.val + 1)) = Scert wp n := by
  rw [Scert_eq_Sr, ← Ec_S, Ec, ← sum_Cfg_eq_LS]
  rfl

end Count

section Main
open APEX.PXP
variable {n : ℕ}

/-! ### Faithfulness of `Hphi` to the paper's Hamiltonian `H_{n,φ}` -/

lemma not_up_self (k : Fin n) (s : Cfg n) : ¬ up k s s := by
  rintro ⟨h1, h2⟩
  have := congrFun h2 k
  rw [Function.update_self, h1] at this
  exact absurd this (by simp)

lemma Rw_rev_zero (ω : ℂ) (J : Fin n → ℝ) {k : Fin n} {s t : Cfg n} (h : up k s t) :
    Rw ω J s t = 0 := by
  by_contra hc
  obtain ⟨k', hk'⟩ := exists_up_of_ne hc
  have := up_nexc h
  have := up_nexc hk'
  omega

/-- Raising matrix element: `⟨s+e_k|H|s⟩ = J_k ω^{Σ_{j>k} s_j}`. -/
theorem Hphi_apply_up (ω : ℂ) (J : Fin n → ℝ) (V : Cfg n → ℝ) {k : Fin n} {s t : Cfg n}
    (h : up k s t) : Hphi ω J V t s = (J k : ℂ) * ω ^ cnt k s := by
  have hts : t ≠ s := by rintro rfl; exact not_up_self k t h
  simp only [Hphi, Hm, Matrix.add_apply, diagonal_apply_ne _ hts, conjTranspose_apply,
    Rw_apply_of_up ω J h, Rw_rev_zero ω J h, star_zero, zero_add, add_zero]

/-- Lowering matrix element: `⟨s|H|s+e_k⟩ = J_k ω̄^{Σ_{j>k} s_j}`. -/
theorem Hphi_apply_down (ω : ℂ) (J : Fin n → ℝ) (V : Cfg n → ℝ) {k : Fin n} {s t : Cfg n}
    (h : up k s t) : Hphi ω J V s t = star ((J k : ℂ) * ω ^ cnt k s) := by
  have hts : s ≠ t := by rintro rfl; exact not_up_self k s h
  simp only [Hphi, Hm, Matrix.add_apply, diagonal_apply_ne _ hts, conjTranspose_apply,
    Rw_apply_of_up ω J h, Rw_rev_zero ω J h, zero_add]

/-- Diagonal: `⟨s|H|s⟩ = V_s`. -/
theorem Hphi_apply_diag (ω : ℂ) (J : Fin n → ℝ) (V : Cfg n → ℝ) (s : Cfg n) :
    Hphi ω J V s s = V s := by
  have h0 : Rw ω J s s = 0 := Rw_apply_of_not ω J (fun k => not_up_self k s)
  simp [Hphi, Hm, h0]

/-- All other matrix elements vanish. -/
theorem Hphi_apply_other (ω : ℂ) (J : Fin n → ℝ) (V : Cfg n → ℝ) {s t : Cfg n} (hst : t ≠ s)
    (h1 : ∀ k, ¬ up k s t) (h2 : ∀ k, ¬ up k t s) : Hphi ω J V t s = 0 := by
  simp [Hphi, Hm, diagonal_apply_ne _ hst, Rw_apply_of_not ω J h1, Rw_apply_of_not ω J h2]

theorem Hphi_isHermitian (ω : ℂ) (J : Fin n → ℝ) (V : Cfg n → ℝ) :
    Matrix.IsHermitian (Hphi ω J V) := by
  unfold Hphi Hm
  refine IsHermitian.add ?_ ?_
  · rw [IsHermitian, diagonal_conjTranspose]; congr 1
  · rw [IsHermitian, conjTranspose_add, conjTranspose_conjTranspose, add_comm]

/-- **FBS3R-W097#3 (Thm 2.1, exact weighted flux certificate).** For the open PXP chain on the
Fibonacci cube `𝒞ₙ` with arbitrary real couplings `J_j` (`j = 1..n`, here `Jp j`), an arbitrary
real static diagonal `V_s`, and the Jordan–Wigner string phase `e^{iφ Σ_{j>i} s_j}` on raising
flips,
`Tr H_{n,φ}⁴ − Tr H_{n,0}⁴ = 8 (cos φ − 1) S_n`, with `S_n = Σ_{j=3}^n w_j F_{n−j+1} R_j`,
`w_j = J_j²`, `R₁ = R₂ = 0`, `R_j = R_{j−1} + R_{j−2} + w_{j−2} F_{j−2}`. -/
theorem weighted_fourth_moment_certificate (n : ℕ) (Jp : ℕ → ℝ) (V : Cfg n → ℝ) (φ : ℝ) :
    trace (Hphi (Complex.exp (φ * Complex.I)) (fun k => Jp (k.val + 1)) V ^ 4) -
      trace (Hphi (Complex.exp (0 * Complex.I)) (fun k => Jp (k.val + 1)) V ^ 4) =
      8 * ((Real.cos φ : ℂ) - 1) * (Scert (fun j => Jp j ^ 2) n : ℂ) := by
  have hω : Complex.normSq (Complex.exp (φ * Complex.I)) = 1 := by
    rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; norm_num
  have h := flux_trace_omega hω (fun k => Jp (k.val + 1)) V
  rw [zero_mul, Complex.exp_zero, h, Complex.exp_ofReal_mul_I_re,
    ← Eflux_eq_Scert (fun j => Jp j ^ 2) n]

/-- The certificate is computed by `O(n)` arithmetic: it is the value of the linear recursion
`(R_j)` together with one running sum (`Scert`, `Rrec`). Closed form of the square count:
`Σ_{v ∈ 𝒞ₙ} Σ_{i<j, v_i=v_j=1} w_i w_j = S_n`. -/
theorem square_count_eq_certificate (n : ℕ) (wp : ℕ → ℝ) :
    Eflux n (fun k => wp (k.val + 1)) = Scert wp n := Eflux_eq_Scert wp n

/-- Byproduct: `|𝒞ₙ| = F_{n+2}`. -/
theorem card_Cfg (n : ℕ) : (Fintype.card (Cfg n) : ℝ) = Nat.fib (n + 2) := by
  rw [← Zc_fib, Zc, ← sum_Cfg_eq_LS]; simp

end Main

end APEX.Archive.W097


