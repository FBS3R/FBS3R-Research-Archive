/-
APEX-S3-9: sub-extensive (Stefan–Boltzmann) bound for the conformal scalar on S³.

For the conformal scalar on S³_R × ℝ (frequencies k·c/R with k² modes, k ≤ N) the number
F_N(n) of Fock states with energy at most n·ħc/R satisfies, for every cut-off N, every n and
every s > 0,

    F_N(n) ≤ exp(n s + π⁴ / (45 s³)),

hence ln F_N(n) ≤ (4/3)(π⁴/15)^{1/4} n^{3/4}.  Ingredients: Rankin's trick, the power series of
−log(1 − y), the closed form of Σ k² r^k, Lazarević's inequality x³ cosh x ≤ sinh³ x, and
ζ(4) = π⁴/90 (Mathlib).
-/
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace APEX.S3.SubExt

open Real

/-- Number of occupation vectors on the modes `L` with total energy ≤ n (as in the core file
`FockBekenstein.fock`). -/
def fock : List ℕ → ℕ → ℕ
  | [], _ => 1
  | f :: r, n => fock r n + if _h : 1 ≤ f ∧ f ≤ n then fock (f :: r) (n - f) else 0
termination_by L n => (L.length, n)
decreasing_by
  · exact Prod.Lex.left _ _ (by simp)
  · exact Prod.Lex.right _ (by omega)

theorem fock_nil (n : ℕ) : fock [] n = 1 := by rw [fock]

theorem fock_cons (f : ℕ) (r : List ℕ) (n : ℕ) :
    fock (f :: r) n = fock r n + if 1 ≤ f ∧ f ≤ n then fock (f :: r) (n - f) else 0 := by
  rw [fock]; simp

/-- conformal scalar on S³: frequency k with k² modes, 1 ≤ k ≤ N -/
def modes : ℕ → List ℕ
  | 0 => []
  | N + 1 => List.replicate ((N + 1) * (N + 1)) (N + 1) ++ modes N

theorem modes_pos : ∀ N, ∀ g ∈ modes N, 1 ≤ g
  | 0 => by simp [modes]
  | N + 1 => by
    intro g hg; simp only [modes, List.mem_append] at hg
    rcases hg with hg | hg
    · rw [List.eq_of_mem_replicate hg]; omega
    · exact modes_pos N g hg

/-! ### Rankin's trick -/

theorem prod_inv_pos (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    ∀ L : List ℕ, (∀ f ∈ L, 1 ≤ f) → 0 < (L.map (fun f => (1 - q ^ f)⁻¹)).prod
  | [], _ => by simp
  | f :: r, h => by
    simp only [List.map_cons, List.prod_cons]
    have hf : q ^ f < 1 := pow_lt_one₀ hq0.le hq1 (by have := h f (by simp); omega)
    exact mul_pos (inv_pos.2 (by linarith)) (prod_inv_pos q hq0 hq1 r (fun g hg => h g (by simp [hg])))

/-- F(n)·qⁿ ≤ Π (1 − q^f)⁻¹ for 0 < q < 1. -/
theorem rankin (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    ∀ L : List ℕ, (∀ f ∈ L, 1 ≤ f) → ∀ n, (fock L n : ℝ) * q ^ n ≤ (L.map (fun f => (1 - q ^ f)⁻¹)).prod
  | [], _, n => by
    rw [fock_nil]; simp only [Nat.cast_one, one_mul, List.map_nil, List.prod_nil]
    exact pow_le_one₀ hq0.le hq1.le
  | f :: r, h, n => by
    have hf1 : 1 ≤ f := h f (by simp)
    have hr : ∀ g ∈ r, 1 ≤ g := fun g hg => h g (by simp [hg])
    have hqf : q ^ f < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
    have hqf0 : 0 < q ^ f := pow_pos hq0 f
    have hPr := prod_inv_pos q hq0 hq1 r hr
    set Pr := (r.map (fun f => (1 - q ^ f)⁻¹)).prod with hPrdef
    simp only [List.map_cons, List.prod_cons]
    rw [← hPrdef]
    induction n using Nat.strongRecOn with
    | _ n ih =>
      have h1 := rankin q hq0 hq1 r hr n
      rw [← hPrdef] at h1
      rw [fock_cons]
      have hinv : 1 ≤ (1 - q ^ f)⁻¹ := by
        rw [le_inv_comm₀ (by norm_num) (by linarith)]; simp; linarith
      by_cases hfn : 1 ≤ f ∧ f ≤ n
      · simp only [hfn, and_self, ite_true, Nat.cast_add]
        have h2 := ih (n - f) (by omega)
        have e : q ^ n = q ^ f * q ^ (n - f) := by rw [← pow_add]; congr 1; omega
        have key : (fock (f :: r) (n - f) : ℝ) * q ^ n ≤ q ^ f * ((1 - q ^ f)⁻¹ * Pr) := by
          rw [e]
          calc (fock (f :: r) (n - f) : ℝ) * (q ^ f * q ^ (n - f))
              = q ^ f * ((fock (f :: r) (n - f) : ℝ) * q ^ (n - f)) := by ring
            _ ≤ q ^ f * ((1 - q ^ f)⁻¹ * Pr) := mul_le_mul_of_nonneg_left h2 hqf0.le
        have hsum : Pr + q ^ f * ((1 - q ^ f)⁻¹ * Pr) = (1 - q ^ f)⁻¹ * Pr := by
          have hne : (1 - q ^ f) ≠ 0 := by linarith
          field_simp
          ring_nf
        nlinarith
      · simp only [hfn, ite_false, add_zero]
        calc (fock r n : ℝ) * q ^ n ≤ Pr := h1
          _ = 1 * Pr := (one_mul _).symm
          _ ≤ (1 - q ^ f)⁻¹ * Pr := mul_le_mul_of_nonneg_right hinv hPr.le

/-! ### Σ k² r^k ≤ r(1+r)/(1−r)³ -/

theorem sq_geom_identity (r : ℝ) : ∀ N : ℕ,
    (1 - r) ^ 3 * ∑ k ∈ Finset.range (N + 1), (k : ℝ) ^ 2 * r ^ k
      = r * (1 + r) - r ^ (N + 1) * (((N : ℝ) + 1 - N * r) ^ 2 + r)
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_range_succ, mul_add, sq_geom_identity r N]
    push_cast
    try ring

theorem sq_geom_le (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), (k : ℝ) ^ 2 * r ^ k ≤ r * (1 + r) / (1 - r) ^ 3 := by
  have hpos : 0 < (1 - r) ^ 3 := pow_pos (by linarith) 3
  rw [le_div_iff₀ hpos, mul_comm, sq_geom_identity r N]
  have : 0 ≤ r ^ (N + 1) * (((N : ℝ) + 1 - N * r) ^ 2 + r) :=
    mul_nonneg (pow_nonneg h0 _) (by positivity)
  linarith

/-! ### Lazarević's inequality x³ cosh x ≤ sinh³ x (x ≥ 0) -/

theorem lazarevic_coeff : ∀ m : ℕ, 4 * ((2 * m + 1) * (2 * m + 2) * (2 * m + 3)) + 3 ≤ 3 ^ (2 * m + 3)
  | 0 => by decide
  | 1 => by decide
  | m + 2 => by
    have ih := lazarevic_coeff (m + 1)
    have e : 3 ^ (2 * (m + 2) + 3) = 9 * 3 ^ (2 * (m + 1) + 3) := by
      rw [show 2 * (m + 2) + 3 = (2 * (m + 1) + 3) + 2 by ring, pow_add]; ring
    rw [e]
    have hp : 4 * ((2 * (m + 2) + 1) * (2 * (m + 2) + 2) * (2 * (m + 2) + 3)) + 3
        ≤ 9 * (4 * ((2 * (m + 1) + 1) * (2 * (m + 1) + 2) * (2 * (m + 1) + 3)) + 3) := by
      ring_nf
      nlinarith [Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 2), Nat.zero_le m]
    omega

theorem lazarevic (x : ℝ) (hx : 0 ≤ x) : x ^ 3 * cosh x ≤ sinh x ^ 3 := by
  -- 4 sinh³ x = sinh 3x − 3 sinh x = Σ (3^{2m+1} − 3) x^{2m+1}/(2m+1)!
  have hs3 := Real.hasSum_sinh (3 * x)
  have hs1 := (Real.hasSum_sinh x).mul_left 3
  have hb := hs3.sub hs1
  have hb' : HasSum (fun m : ℕ => ((3 : ℝ) ^ (2 * m + 1) - 3) * (x ^ (2 * m + 1) / ((2 * m + 1).factorial)))
      (4 * sinh x ^ 3) := by
    have : sinh (3 * x) - 3 * sinh x = 4 * sinh x ^ 3 := by rw [Real.sinh_three_mul]; ring
    rw [← this]
    convert hb using 1
    funext m; rw [mul_pow]; ring
  -- 4 x³ cosh x = Σ 4 x^{2m+3}/(2m)!
  have ha : HasSum (fun m : ℕ => 4 * x ^ 3 * (x ^ (2 * m) / ((2 * m).factorial))) (4 * x ^ 3 * cosh x) :=
    (Real.hasSum_cosh x).mul_left (4 * x ^ 3)
  -- shift the sinh series by one
  have hb1 : HasSum (fun m : ℕ => ((3 : ℝ) ^ (2 * (m + 1) + 1) - 3) *
      (x ^ (2 * (m + 1) + 1) / ((2 * (m + 1) + 1).factorial))) (4 * sinh x ^ 3) := by
    have := (hasSum_nat_add_iff' 1).2 hb'
    simpa using this
  have hle : ∀ m : ℕ, 4 * x ^ 3 * (x ^ (2 * m) / ((2 * m).factorial))
      ≤ ((3 : ℝ) ^ (2 * (m + 1) + 1) - 3) * (x ^ (2 * (m + 1) + 1) / ((2 * (m + 1) + 1).factorial)) := by
    intro m
    have hf : ((2 * (m + 1) + 1).factorial : ℝ)
        = ((2 * m + 1) * (2 * m + 2) * (2 * m + 3) : ℝ) * ((2 * m).factorial) := by
      have : 2 * (m + 1) + 1 = 2 * m + 3 := by ring
      rw [this]
      rw [show 2 * m + 3 = (2 * m + 2) + 1 by ring, Nat.factorial_succ,
        show 2 * m + 2 = (2 * m + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hc := lazarevic_coeff m
    have hc' : (4 * ((2 * m + 1) * (2 * m + 2) * (2 * m + 3)) : ℝ) ≤ (3 : ℝ) ^ (2 * m + 3) - 3 := by
      have := (Nat.cast_le (α := ℝ)).2 hc
      push_cast at this
      linarith
    have hpos : (0 : ℝ) < (2 * m).factorial := by exact_mod_cast Nat.factorial_pos _
    have hpos3 : (0 : ℝ) < (2 * m + 1) * (2 * m + 2) * (2 * m + 3) := by positivity
    rw [hf, show 2 * (m + 1) + 1 = 2 * m + 3 by ring]
    rw [show x ^ (2 * m + 3) = x ^ 3 * x ^ (2 * m) by ring]
    have hx2 : 0 ≤ x ^ 3 * x ^ (2 * m) := by positivity
    rw [div_mul_eq_div_div] at *
    field_simp
    have : 4 * ((2 * (m:ℝ) + 1) * (2 * m + 2) * (2 * m + 3)) * (x ^ 3 * x ^ (2 * m))
        ≤ ((3 : ℝ) ^ (2 * m + 3) - 3) * (x ^ 3 * x ^ (2 * m)) := mul_le_mul_of_nonneg_right hc' hx2
    nlinarith
  have := hasSum_le hle ha hb1
  linarith

/-- r(1+r)/(1−r)³ ≤ 2/u³ for r = e^{−u}, u > 0 -/
theorem geom_le_cube (u : ℝ) (hu : 0 < u) :
    exp (-u) * (1 + exp (-u)) / (1 - exp (-u)) ^ 3 ≤ 2 / u ^ 3 := by
  set x := u / 2 with hxdef
  have hx : 0 < x := by positivity
  have hL := lazarevic x hx.le
  have hr1 : exp (-u) < 1 := by
    have := Real.exp_lt_exp.2 (show -u < 0 by linarith); simpa using this
  have hpos : 0 < (1 - exp (-u)) ^ 3 := pow_pos (by linarith) 3
  rw [div_le_div_iff₀ hpos (by positivity)]
  -- express everything through e^{x}
  have hu2 : u = 2 * x := by rw [hxdef]; ring
  have ex : exp (-u) = exp (-x) * exp (-x) := by rw [← exp_add]; congr 1; rw [hu2]; ring
  have hsinh : sinh x = (exp x - exp (-x)) / 2 := Real.sinh_eq x
  have hcosh : cosh x = (exp x + exp (-x)) / 2 := Real.cosh_eq x
  have hinv : exp x * exp (-x) = 1 := by rw [← exp_add]; simp
  set a := exp x with ha
  set b := exp (-x) with hb
  have ha0 : 0 < a := exp_pos x
  have hb0 : 0 < b := exp_pos (-x)
  rw [ex, hu2]
  rw [hsinh, hcosh] at hL
  -- hL : x³ (a+b)/2 ≤ ((a−b)/2)³ ; goal: b²(1+b²)(2x)³ ≤ 2 (1−b²)³
  have hab3 : a * b ^ 3 = b ^ 2 := by
    rw [show a * b ^ 3 = (a * b) * b ^ 2 by ring, hinv, one_mul]
  have key : (2 * x) ^ 3 * (b * b * (1 + b * b)) = 16 * b ^ 3 * (x ^ 3 * ((a + b) / 2)) := by
    linear_combination (-8 * x ^ 3) * hab3
  have key2 : 2 * (1 - b * b) ^ 3 = 16 * b ^ 3 * ((a - b) / 2) ^ 3 := by
    linear_combination (-2 * ((1 - b ^ 2) ^ 2 + (1 - b ^ 2) * (a * b - b ^ 2) + (a * b - b ^ 2) ^ 2)) * hinv
  rw [mul_comm (b * b * (1 + b * b)), key, key2]
  exact mul_le_mul_of_nonneg_left hL (by positivity)

/-! ### assembling the bound -/

theorem modes_sum (r : ℝ) : ∀ N, ((modes N).map (fun f => r ^ f)).sum
    = ∑ k ∈ Finset.range (N + 1), (k : ℝ) ^ 2 * r ^ k
  | 0 => by simp [modes]
  | N + 1 => by
    rw [Finset.sum_range_succ, ← modes_sum r N]
    simp only [modes, List.map_append, List.sum_append, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul]
    push_cast; ring

theorem log_series (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) : ∀ L : List ℕ, (∀ f ∈ L, 1 ≤ f) →
    HasSum (fun j : ℕ => (L.map (fun f => (q ^ f) ^ (j + 1) / (j + 1))).sum)
      (L.map (fun f => -log (1 - q ^ f))).sum
  | [], _ => by simp
  | f :: r, h => by
    simp only [List.map_cons, List.sum_cons]
    have hf : |q ^ f| < 1 := by
      rw [abs_of_pos (pow_pos hq0 f)]; exact pow_lt_one₀ hq0.le hq1 (by have := h f (by simp); omega)
    exact (hasSum_pow_div_log_of_abs_lt_one hf).add
      (log_series q hq0 hq1 r (fun g hg => h g (by simp [hg])))

theorem prod_eq_exp (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) : ∀ L : List ℕ, (∀ f ∈ L, 1 ≤ f) →
    (L.map (fun f => (1 - q ^ f)⁻¹)).prod = exp ((L.map (fun f => -log (1 - q ^ f))).sum)
  | [], _ => by simp
  | f :: r, h => by
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    have hf : 0 < 1 - q ^ f := by
      have := pow_lt_one₀ hq0.le hq1 (show f ≠ 0 by have := h f (by simp); omega); linarith
    rw [exp_add, prod_eq_exp q hq0 hq1 r (fun g hg => h g (by simp [hg])), exp_neg, exp_log hf]

theorem zeta4_shift : HasSum (fun j : ℕ => 1 / ((j : ℝ) + 1) ^ 4) (π ^ 4 / 90) := by
  have := (hasSum_nat_add_iff' 1).2 hasSum_zeta_four
  simpa using this

/-- **Sub-extensive bound.**  For every cut-off N, every n and every s > 0:
F_N(n) ≤ exp(n s + π⁴/(45 s³)). -/
theorem fock_le_exp (N n : ℕ) (s : ℝ) (hs : 0 < s) :
    (fock (modes N) n : ℝ) ≤ exp (n * s + π ^ 4 / (45 * s ^ 3)) := by
  set q := exp (-s) with hqdef
  have hq0 : 0 < q := exp_pos _
  have hq1 : q < 1 := by
    have h := Real.exp_lt_exp.2 (show -s < 0 by linarith)
    rw [Real.exp_zero] at h; exact h
  have hR := rankin q hq0 hq1 (modes N) (modes_pos N) n
  rw [prod_eq_exp q hq0 hq1 (modes N) (modes_pos N)] at hR
  set S := ((modes N).map (fun f => -log (1 - q ^ f))).sum with hSdef
  -- S ≤ π⁴/(45 s³)
  have hser := log_series q hq0 hq1 (modes N) (modes_pos N)
  have hterm : ∀ j : ℕ, ((modes N).map (fun f => (q ^ f) ^ (j + 1) / (j + 1))).sum
      ≤ 2 / s ^ 3 * (1 / ((j : ℝ) + 1) ^ 4) := by
    intro j
    have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have e1 : (modes N).map (fun f => (q ^ f) ^ (j + 1) / (j + 1))
        = (modes N).map (fun f => (1 / ((j : ℝ) + 1)) * (q ^ (j + 1)) ^ f) := by
      apply List.map_congr_left; intro f _; rw [← pow_mul, ← pow_mul, mul_comm f]; ring
    rw [e1, List.sum_map_mul_left]
    have e2 : (modes N).map (HPow.hPow (q ^ (j + 1))) = (modes N).map (fun f => (q ^ (j + 1)) ^ f) := rfl
    rw [e2, modes_sum]
    have hr : q ^ (j + 1) = exp (-(((j : ℝ) + 1) * s)) := by
      rw [hqdef, ← exp_nat_mul]; congr 1; push_cast; ring
    have hu : 0 < ((j : ℝ) + 1) * s := by positivity
    have hr0 : 0 ≤ q ^ (j + 1) := (pow_pos hq0 _).le
    have hr1 : q ^ (j + 1) < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
    have h1 := sq_geom_le (q ^ (j + 1)) hr0 hr1 N
    have h2 := geom_le_cube (((j : ℝ) + 1) * s) hu
    rw [← hr] at h2
    have h3 := h1.trans h2
    calc 1 / ((j : ℝ) + 1) * ∑ k ∈ Finset.range (N + 1), (k : ℝ) ^ 2 * (q ^ (j + 1)) ^ k
        ≤ 1 / ((j : ℝ) + 1) * (2 / (((j : ℝ) + 1) * s) ^ 3) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 2 / s ^ 3 * (1 / ((j : ℝ) + 1) ^ 4) := by field_simp
  have hS : S ≤ 2 / s ^ 3 * (π ^ 4 / 90) := hasSum_le hterm hser (zeta4_shift.mul_left _)
  have hS' : S ≤ π ^ 4 / (45 * s ^ 3) := by
    have : 2 / s ^ 3 * (π ^ 4 / 90) = π ^ 4 / (45 * s ^ 3) := by field_simp; ring
    linarith
  -- combine with Rankin
  have hqn : q ^ n = exp (-(n * s)) := by rw [hqdef, ← exp_nat_mul]; ring_nf
  rw [hqn] at hR
  have : (fock (modes N) n : ℝ) ≤ exp S * exp (n * s) := by
    have hpos := exp_pos (-(n * s))
    have := (le_div_iff₀ hpos).2 hR
    rw [div_eq_mul_inv, ← exp_neg, neg_neg] at this; exact this
  calc (fock (modes N) n : ℝ) ≤ exp S * exp (n * s) := this
    _ = exp (n * s + S) := by rw [← exp_add, add_comm]
    _ ≤ exp (n * s + π ^ 4 / (45 * s ^ 3)) := exp_le_exp.2 (by linarith)

theorem fock_zero : ∀ L : List ℕ, fock L 0 = 1
  | [] => fock_nil 0
  | f :: r => by
    rw [fock_cons, fock_zero r]
    have : ¬ (1 ≤ f ∧ f ≤ 0) := by omega
    simp only [this, ite_false, add_zero]

/-- **Stefan–Boltzmann law as an exact inequality.**  For every cut-off N and every n:
ln F_N(n) ≤ (4/3)(π⁴/15)^{1/4} · n^{3/4}. -/
theorem fock_le_three_quarter (N n : ℕ) :
    (fock (modes N) n : ℝ) ≤ exp (4 / 3 * (π ^ 4 / 15) ^ ((1 : ℝ) / 4) * (n : ℝ) ^ ((3 : ℝ) / 4)) := by
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0; rw [fock_zero]; simp
  set a := (π ^ 4 / 15) ^ ((1 : ℝ) / 4) with hadef
  set t := (n : ℝ) ^ ((1 : ℝ) / 4) with htdef
  have hp : 0 < π ^ 4 / 15 := by positivity
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have ha : 0 < a := Real.rpow_pos_of_pos hp _
  have ht : 0 < t := Real.rpow_pos_of_pos hnR _
  have ha4 : a ^ 4 = π ^ 4 / 15 := by
    rw [hadef, ← Real.rpow_natCast, ← Real.rpow_mul hp.le]; norm_num
  have ht4 : t ^ 4 = n := by
    rw [htdef, ← Real.rpow_natCast, ← Real.rpow_mul hnR.le]; norm_num
  have ht3 : t ^ 3 = (n : ℝ) ^ ((3 : ℝ) / 4) := by
    rw [htdef, ← Real.rpow_natCast, ← Real.rpow_mul hnR.le]; norm_num
  have h := fock_le_exp N n (a / t) (div_pos ha ht)
  have hval : (n : ℝ) * (a / t) + π ^ 4 / (45 * (a / t) ^ 3) = 4 / 3 * a * t ^ 3 := by
    have hnt : (n : ℝ) = t ^ 4 := ht4.symm
    have hpi : π ^ 4 = 15 * a ^ 4 := by rw [ha4]; ring
    rw [hnt, hpi]; field_simp; ring
  rw [hval, ht3] at h
  exact h

/-- **Gravitational corollary (conditional).**  If the energy budget obeys the static closed
universe bound E ≤ (3π/4) R c⁴/G, i.e. n = E R/(ħc) ≤ (3π/4) X² with X = R/ℓ_P, then
ln F ≤ (4/3)(π⁴/15)^{1/4} (3π/4)^{3/4} X^{3/2}.  The hypothesis is classical general relativity
(the Einstein static universe with Λ ≥ 0); it is an assumption, not proved here. -/
theorem fock_le_planck (N n : ℕ) (X : ℝ) (hX : 0 ≤ X) (hn : (n : ℝ) ≤ 3 * π / 4 * X ^ 2) :
    (fock (modes N) n : ℝ) ≤ exp (4 / 3 * (π ^ 4 / 15) ^ ((1 : ℝ) / 4) *
      ((3 * π / 4) ^ ((3 : ℝ) / 4) * X ^ ((3 : ℝ) / 2))) := by
  refine (fock_le_three_quarter N n).trans (exp_le_exp.2 ?_)
  have hc : 0 ≤ 4 / 3 * (π ^ 4 / 15) ^ ((1 : ℝ) / 4) := by positivity
  apply mul_le_mul_of_nonneg_left _ hc
  have h1 : (n : ℝ) ^ ((3 : ℝ) / 4) ≤ (3 * π / 4 * X ^ 2) ^ ((3 : ℝ) / 4) :=
    Real.rpow_le_rpow (by positivity) hn (by norm_num)
  have h2 : (3 * π / 4 * X ^ 2) ^ ((3 : ℝ) / 4) = (3 * π / 4) ^ ((3 : ℝ) / 4) * X ^ ((3 : ℝ) / 2) := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hX]
    norm_num
  linarith

end APEX.S3.SubExt
