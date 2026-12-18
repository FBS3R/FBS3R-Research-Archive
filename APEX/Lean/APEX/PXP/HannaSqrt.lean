import APEX.PXP.DescentSignature

/-!
# APEX-PXP-19: Hanna's sequence A185071 is `≡ 1 (mod 10)`

OEIS A185071 (P. D. Hanna, 2012): `a(n) = (2n)! [x^{2n}] (cos x cosh x - sin x sinh x)^{-1/2}`,
`1, 1, 11, 311, 17401, 1605121, …`.  The entry records the observation
"every term is congruent to 1 modulo 10".  We prove it for all `n`, and we prove that
`a(n) mod m` is eventually periodic for every odd `m`, with the explicit formula
`a(n) ≡ (2n)! [x^{2n}] f^{(m-1)/2} (mod m)`.

Everything is phrased in the Hurwitz (binomial-convolution) ring, so no factorial is
ever divided:

* `fco j` are the exponential-generating-function coefficients of
  `f = cos x cosh x - sin x sinh x`, namely `(-4)^q` at `j = 4q`, `-2(-4)^q` at `j = 4q+2`;
* `sco j` are those of `s = sin x cosh x`, so that `f' = -2 s`;
* `g` is defined by the integer recursion that encodes the ODE `f g' = s g`, `g 0 = 1`.

`hanna_sq` proves `g * g * f = 1` in the Hurwitz ring over `ℤ`, i.e. the e.g.f. of `g`
is the unique series `G` with `G(0) = 1` and `G^2 f = 1`, so `g (2n) = A185071(n)`.

Main results:
* `hanna_mod_ten`  : `g (2n) % 10 = 1` for all `n`;
* `hanna_mod_two`  : `g` is `cosh` modulo `2` (`g (2n)` odd, `g (2n+1)` even);
* `hanna_mod_five` : `g (2n) ≡ 1 (mod 5)`;
* `hanna_odd_formula` : for odd `m = 2k+1`, `g ≡ f^k` in the Hurwitz ring over `ℤ/m`;
* `hanna_odd_periodic` : for odd `m`, `n ↦ g (2n) mod m` is eventually periodic.
-/

namespace APEX.PXP.HannaSqrt

open Finset
open scoped BigOperators
open APEX.PXP.HurwitzPeriodicity
open APEX.PXP.DescentSignature
open APEX.PXP.DescentSignature.Hur

/-! ## The sequences -/

/-- E.g.f. coefficients of `cos x cosh x - sin x sinh x`. -/
def fco (j : ℕ) : ℤ :=
  if j % 4 = 0 then (-4) ^ (j / 4) else if j % 4 = 2 then -2 * (-4) ^ (j / 4) else 0

/-- E.g.f. coefficients of `sin x cosh x`. -/
def sco (j : ℕ) : ℤ :=
  if j % 4 = 1 then (-4) ^ (j / 4) else if j % 4 = 3 then 2 * (-4) ^ (j / 4) else 0

/-- The integer recursion `f · g' = s · g`, `g 0 = 1` (Hurwitz form, using `f 0 = 1`). -/
def g : ℕ → ℤ
  | 0 => 1
  | n + 1 => (∑ k ∈ range (n + 1), (n.choose k : ℤ) * sco k * g (n - k))
      - ∑ k ∈ range n, (n.choose (k + 1) : ℤ) * fco (k + 1) * g (n - k)
decreasing_by all_goals omega

/-- `A185071(n) = g (2n)`. -/
def a (n : ℕ) : ℤ := g (2 * n)

theorem decomp (j : ℕ) : ∃ q r, r < 4 ∧ j = 4 * q + r :=
  ⟨j / 4, j % 4, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod j 4).symm⟩

@[simp] theorem fco_zero : fco 0 = 1 := by simp [fco]

/-- `f' = -2 s`. -/
theorem fco_succ (j : ℕ) : fco (j + 1) = -2 * sco j := by
  obtain ⟨q, r, hr, rfl⟩ := decomp j
  interval_cases r
  · simp [fco, sco, show (4 * q + 0 + 1) % 4 = 1 by omega, show (4 * q + 0) % 4 = 0 by omega]
  · simp [fco, sco, show (4 * q + 1 + 1) % 4 = 2 by omega, show (4 * q + 1) % 4 = 1 by omega,
      show (4 * q + 1 + 1) / 4 = q by omega, show (4 * q + 1) / 4 = q by omega]
  · simp [fco, sco, show (4 * q + 2 + 1) % 4 = 3 by omega, show (4 * q + 2) % 4 = 2 by omega]
  · simp [fco, sco, show (4 * q + 3 + 1) % 4 = 0 by omega, show (4 * q + 3) % 4 = 3 by omega,
      show (4 * q + 3 + 1) / 4 = q + 1 by omega, show (4 * q + 3) / 4 = q by omega, pow_succ]
    ring

/-- The recurrence `f(j+4) = -4 f(j)`. -/
theorem fco_add_four (j : ℕ) : fco (j + 4) = -4 * fco j := by
  obtain ⟨q, r, hr, rfl⟩ := decomp j
  have h1 : (4 * q + r + 4) % 4 = r := by omega
  have h2 : (4 * q + r + 4) / 4 = q + 1 := by omega
  have h3 : (4 * q + r) % 4 = r := by omega
  have h4 : (4 * q + r) / 4 = q := by omega
  interval_cases r <;> simp [fco, h1, h2, h3, h4, pow_succ] <;> ring

/-- The defining ODE `f · shift g = s · g` in the Hurwitz ring over `ℤ`. -/
theorem g_ode : hmul fco (shift g) = hmul sco g := by
  funext n
  rw [hmul_choose, hmul_choose, Finset.sum_range_succ']
  have hg : g (n + 1) = (∑ k ∈ range (n + 1), (n.choose k : ℤ) * sco k * g (n - k))
      - ∑ k ∈ range n, (n.choose (k + 1) : ℤ) * fco (k + 1) * g (n - k) := by
    rw [g]
  have hs : ∑ k ∈ range n, (n.choose (k + 1) : ℤ) * fco (k + 1) * shift g (n - (k + 1)) =
      ∑ k ∈ range n, (n.choose (k + 1) : ℤ) * fco (k + 1) * g (n - k) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    simp only [shift, show n - (k + 1) + 1 = n - k by omega]
  rw [hs]
  simp only [Nat.choose_zero_right, Nat.cast_one, fco_zero, one_mul, Nat.sub_zero, shift]
  rw [hg]
  ring

/-! ## The Hurwitz ring: shift as a derivation -/

section Deriv
variable {R : Type} [CommRing R]

/-- The shift (derivative) on `Hur R`. -/
def sh (a : Hur R) : Hur R := ofSeq (shift (toSeq a))

@[simp] theorem sh_apply (a : Hur R) (n : ℕ) : sh a n = a (n + 1) := rfl

theorem sh_mul (a b : Hur R) : sh (a * b) = sh a * b + a * sh b := shift_hmul a b

theorem eq_one_of_sh {P : Hur R} (h0 : P 0 = 1) (hs : sh P = 0) : P = 1 := by
  funext n
  cases n with
  | zero => simpa using h0
  | succ n =>
    have := congrFun hs n
    simpa using this

theorem mul_apply_zero (a b : Hur R) : (a * b) 0 = a 0 * b 0 := hmul_at_zero a b

/-- Abstract square-root lemma: if `f' = -2s` and `f g' = s g` with `f 0 = g 0 = 1`,
then `g^2 f = 1`. -/
theorem sq_mul_eq_one (F S G : Hur R) (hF0 : F 0 = 1) (hG0 : G 0 = 1)
    (hFs : sh F = -(S + S)) (hode : F * sh G = S * G) : G * G * F = 1 := by
  apply eq_one_of_sh
  · rw [mul_apply_zero, mul_apply_zero, hF0, hG0]; ring
  · rw [sh_mul, sh_mul]
    linear_combination (G + G) * hode + G * G * hFs

end Deriv

/-! ## Reductions -/

/-- Reduction of an integer sequence to `Hur (ZMod m)`. -/
def red (m : ℕ) (u : ℕ → ℤ) : Hur (ZMod m) := ofSeq fun n => (u n : ZMod m)

theorem red_mul (m : ℕ) (u v : ℕ → ℤ) : red m u * red m v = red m (hmul u v) := by
  funext n
  exact (map_hmul (Int.castRingHom (ZMod m)) u v n).symm

theorem red_ode (m : ℕ) : red m fco * sh (red m g) = red m sco * red m g := by
  have : sh (red m g) = red m (shift g) := rfl
  rw [this, red_mul, red_mul, g_ode]

theorem red_shF (m : ℕ) : sh (red m fco) = -(red m sco + red m sco) := by
  funext n
  show ((fco (n + 1) : ℤ) : ZMod m) = -((sco n : ZMod m) + (sco n : ZMod m))
  rw [fco_succ]; push_cast; ring

theorem red_sq (m : ℕ) : red m g * red m g * red m fco = 1 :=
  sq_mul_eq_one _ _ _ (by simp [red, ofSeq]) (by simp [red, ofSeq, g]) (red_shF m) (red_ode m)

/-- Over `ℤ`: `g * g * f = 1` in the Hurwitz ring, i.e. the e.g.f. of `g` is
`(cos x cosh x - sin x sinh x)^{-1/2}`; hence `a n = A185071(n)`. -/
theorem hanna_sq : hmul (hmul g g) fco = hunit := by
  have h := sq_mul_eq_one (R := ℤ) (ofSeq fco) (ofSeq sco) (ofSeq g) (by simp [ofSeq])
    (by simp [ofSeq, g])
    (by funext n; show fco (n + 1) = -(sco n + sco n); rw [fco_succ]; ring)
    g_ode
  exact h

theorem hanna_sq_choose (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : ℤ) * hmul g g k * fco (n - k) =
      if n = 0 then 1 else 0 := by
  rw [← hmul_choose]; exact congrFun hanna_sq n

/-! ## Modulo 2: `g ≡ cosh` -/

theorem fco_mod_two (j : ℕ) : (fco j : ZMod 2) = if j = 0 then 1 else 0 := by
  obtain ⟨q, r, hr, rfl⟩ := decomp j
  have h3 : (4 * q + r) % 4 = r := by omega
  have h4 : (4 * q + r) / 4 = q := by omega
  have hneg : ((-4 : ℤ) : ZMod 2) = 0 := by decide
  interval_cases r
  · rcases q with _ | q
    · simp [fco]
    · have : 4 * (q + 1) + 0 ≠ 0 := by omega
      simp only [fco, h3, h4, ite_true, if_neg this]
      push_cast
      rw [pow_succ]; simp [show ((-4 : ZMod 2)) = 0 by decide]
  · simp [fco, h3]
  · have : 4 * q + 2 ≠ 0 := by omega
    simp only [fco, h3, h4, if_neg this]
    push_cast
    simp [show ((-2 : ZMod 2)) = 0 by decide]
  · simp [fco, h3]

theorem sco_mod_two (j : ℕ) : (sco j : ZMod 2) = if j = 1 then 1 else 0 := by
  obtain ⟨q, r, hr, rfl⟩ := decomp j
  have h3 : (4 * q + r) % 4 = r := by omega
  have h4 : (4 * q + r) / 4 = q := by omega
  interval_cases r
  · have : 4 * q + 0 ≠ 1 := by omega
    simp [sco, h3, this]
  · rcases q with _ | q
    · simp [sco]
    · have : 4 * (q + 1) + 1 ≠ 1 := by omega
      simp only [sco, h3, h4, ite_true, if_neg this]
      push_cast
      rw [pow_succ]; simp [show ((-4 : ZMod 2)) = 0 by decide]
  · have : 4 * q + 2 ≠ 1 := by omega
    simp [sco, h3, this]
  · have : 4 * q + 3 ≠ 1 := by omega
    simp only [sco, h3, h4, if_neg this]
    push_cast
    simp [show ((2 : ZMod 2)) = 0 by decide]

/-- Modulo 2 the ODE becomes `g(n+1) = n · g(n-1)`. -/
theorem g_step_mod_two (n : ℕ) :
    (g (n + 1) : ZMod 2) = if n = 0 then 0 else (n : ZMod 2) * (g (n - 1) : ZMod 2) := by
  have h := congrFun (red_ode 2) n
  have hF : red 2 fco = 1 := by
    funext j; simp [red, ofSeq, fco_mod_two]
  rw [hF, one_mul] at h
  change (g (n + 1) : ZMod 2) =
    hmul (fun j => (sco j : ZMod 2)) (fun j => (g j : ZMod 2)) n at h
  rw [h, hmul_choose]
  rcases n with _ | n
  · simp [red, ofSeq, sco_mod_two]
  · rw [Finset.sum_eq_single 1]
    · simp [red, ofSeq, sco_mod_two]
    · intro k _ hk; simp [red, ofSeq, sco_mod_two, hk]
    · intro h1; simp at h1

theorem hanna_mod_two (n : ℕ) : (g (2 * n) : ZMod 2) = 1 ∧ (g (2 * n + 1) : ZMod 2) = 0 := by
  induction n with
  | zero =>
    refine ⟨by simp [g], ?_⟩
    rw [g_step_mod_two]; simp
  | succ n ih =>
    have e1 : (g (2 * (n + 1)) : ZMod 2) = 1 := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, g_step_mod_two]
      simp only [show 2 * n + 1 ≠ 0 by omega, if_false, show 2 * n + 1 - 1 = 2 * n by omega,
        ih.1, mul_one]
      push_cast
      simp [show (2 : ZMod 2) = 0 by decide]
    refine ⟨e1, ?_⟩
    rw [show 2 * (n + 1) + 1 = (2 * n + 2) + 1 by ring, g_step_mod_two]
    simp only [show 2 * n + 2 ≠ 0 by omega, if_false]
    push_cast
    simp [show (2 : ZMod 2) = 0 by decide]

/-! ## Modulo 5: `g ≡ f^2 ≡ 3 (e^x + e^{-x})` -/

/-- Exponential sequences `n ↦ c^n` in the Hurwitz ring. -/
def E {R : Type} [CommRing R] (c : R) : Hur R := ofSeq fun n => c ^ n

theorem E_mul {R : Type} [CommRing R] (c d : R) : E c * E d = E (c + d) := by
  funext n
  change hmul (fun n => c ^ n) (fun n => d ^ n) n = (c + d) ^ n
  rw [hmul_choose, add_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem E_zero {R : Type} [CommRing R] : E (0 : R) = 1 := by
  funext n
  rw [Hur.one_apply]
  show (0 : R) ^ n = _
  rcases n with _ | n <;> simp

theorem pow_four_mod_five (t : ZMod 5) (ht : t ≠ 0) : t ^ 4 = 1 := by
  revert t; decide

theorem fco_mod_five (j : ℕ) :
    (fco j : ZMod 5) = 1 ^ j + 4 ^ j + 2 ^ j + 2 ^ j + 3 ^ j + 3 ^ j := by
  obtain ⟨q, r, hr, rfl⟩ := decomp j
  have h3 : (4 * q + r) % 4 = r := by omega
  have h4 : (4 * q + r) / 4 = q := by omega
  have hp (t : ZMod 5) (ht : t ≠ 0) : t ^ (4 * q + r) = t ^ r := by
    rw [pow_add, pow_mul, pow_four_mod_five t ht, one_pow, one_mul]
  rw [hp 4 (by decide), hp 2 (by decide), hp 3 (by decide), one_pow]
  interval_cases r <;> simp only [fco, h3, h4] <;> push_cast <;>
    (try simp only [show ((-4 : ZMod 5)) = 1 by decide, one_pow, mul_one]) <;> decide

theorem five_eq_zero : (5 : Hur (ZMod 5)) = 0 := by
  have : (5 : Hur (ZMod 5)) = 1 + 1 + 1 + 1 + 1 := by norm_num
  rw [this]
  funext n
  simp only [Hur.add_apply, Hur.one_apply, Hur.zero_apply]
  split <;> decide

theorem red_five_fco :
    red 5 fco = E 1 + E 4 + E 2 + E 2 + E 3 + E 3 := by
  funext j
  simp only [Hur.add_apply]
  exact fco_mod_five j

/-- Modulo 5, `f^2 = 3 (e^x + e^{-x})`. -/
theorem fsq_mod_five :
    red 5 fco * red 5 fco = E 1 + E 4 + E 1 + E 4 + E 1 + E 4 := by
  rw [red_five_fco]
  have e (c d t : ZMod 5) (h : c + d = t) : E c * E d = E t := by rw [E_mul, h]
  have haa := e 1 1 2 (by decide)
  have hbb := e 4 4 3 (by decide)
  have hcc := e 2 2 4 (by decide)
  have hdd := e 3 3 1 (by decide)
  have hab := e 1 4 0 (by decide)
  have hac := e 1 2 3 (by decide)
  have had := e 1 3 4 (by decide)
  have hbc := e 4 2 1 (by decide)
  have hbd := e 4 3 2 (by decide)
  have hcd := e 2 3 0 (by decide)
  rw [E_zero] at hab hcd
  linear_combination haa + hbb + 4 * hcc + 4 * hdd + 2 * hab + 4 * hac + 4 * had
    + 4 * hbc + 4 * hbd + 8 * hcd + (E 1 + E 4 + E 2 + E 3 + 2) * five_eq_zero

/-- In `Hur (ZMod m)` every normalized series has `u^m = 1`. -/
theorem pow_modulus (m : ℕ) (hm : 0 < m) (u : Hur (ZMod m)) (hu : u 0 = 1) : u ^ m = 1 := by
  rw [pow_eq_hpow]
  exact hpow_modulus m hm u hu

theorem red_g0 (m : ℕ) : red m g 0 = 1 := by simp [red, ofSeq, g]
theorem red_f0 (m : ℕ) : red m fco 0 = 1 := by simp [red, ofSeq]

/-- For odd `m = 2k+1`: `g ≡ f^k` in the Hurwitz ring over `ℤ/m`. -/
theorem hanna_odd_formula (k : ℕ) : red (2 * k + 1) g = red (2 * k + 1) fco ^ k := by
  set G := red (2 * k + 1) g
  set F := red (2 * k + 1) fco
  have h : G * G * F = 1 := red_sq _
  have hm : G ^ (2 * k + 1) = 1 := pow_modulus _ (by omega) G (red_g0 _)
  calc G = G * (G * G * F) ^ k := by rw [h, one_pow, mul_one]
    _ = G ^ (2 * k + 1) * F ^ k := by ring
    _ = F ^ k := by rw [hm, one_mul]

theorem hanna_mod_five (n : ℕ) : (g (2 * n) : ZMod 5) = 1 := by
  have h := congrFun (hanna_odd_formula 2) (2 * n)
  rw [pow_two, fsq_mod_five] at h
  change (g (2 * n) : ZMod 5) = _ at h
  rw [h]
  simp only [Hur.add_apply]
  simp only [E, ofSeq, one_pow, pow_mul]
  have : (4 : ZMod 5) ^ 2 = 1 := by decide
  rw [this, one_pow]
  decide

/-- **Main theorem.** Every term of A185071 is `≡ 1 (mod 10)`. -/
theorem hanna_mod_ten (n : ℕ) : a n % 10 = 1 := by
  have h2 := (hanna_mod_two n).1
  have h5 := hanna_mod_five n
  have d2 : (2 : ℤ) ∣ g (2 * n) - 1 := by
    have : ((g (2 * n) - 1 : ℤ) : ZMod 2) = 0 := by push_cast; rw [h2]; ring
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp this
  have d5 : (5 : ℤ) ∣ g (2 * n) - 1 := by
    have : ((g (2 * n) - 1 : ℤ) : ZMod 5) = 0 := by push_cast; rw [h5]; ring
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp this
  unfold a
  omega

/-! ## Periodicity modulo every odd integer -/

theorem fco_recurrence : HasRecurrence fco :=
  ⟨4, by norm_num, ![-4, 0, 0, 0], fun n => by
    rw [fco_add_four]; simp [Fin.sum_univ_four]⟩

theorem hanna_odd_periodic (k : ℕ) :
    EventuallyPeriodic (fun n => (a n : ZMod (2 * k + 1))) := by
  have hR : HasRecurrence ((Int.castRingHom (ZMod (2 * k + 1))) ∘ fco) :=
    recurrence_map (Int.castRingHom (ZMod (2 * k + 1))) fco_recurrence
  have hF : Recognizable (toSeq (red (2 * k + 1) fco)) := recognizable_of_recurrence hR
  have hP : Recognizable (toSeq (red (2 * k + 1) fco ^ k)) := by
    rw [pow_eq_hpow]; exact recognizable_pow hF k
  have : NeZero (2 * k + 1) := ⟨by omega⟩
  obtain ⟨N, T, hT, hper⟩ := eventuallyPeriodic_of_recognizable hP
  refine ⟨N, T, hT, fun n hn => ?_⟩
  have e := hanna_odd_formula k
  have h1 := congrFun e (2 * (n + T))
  have h2 := congrFun e (2 * n)
  change (g (2 * (n + T)) : ZMod (2 * k + 1)) = _ at h1
  change (g (2 * n) : ZMod (2 * k + 1)) = _ at h2
  change (g (2 * (n + T)) : ZMod (2 * k + 1)) = (g (2 * n) : ZMod (2 * k + 1))
  rw [h1, h2]
  -- period `2T` in the index of `f^k`
  have step : ∀ i, (toSeq (red (2 * k + 1) fco ^ k)) (2 * n + T * i) =
      (toSeq (red (2 * k + 1) fco ^ k)) (2 * n) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [show 2 * n + T * (i + 1) = (2 * n + T * i) + T by ring, hper _ (by omega), ih]
  have := step 2
  rw [show 2 * n + T * 2 = 2 * (n + T) by ring] at this
  exact this

/-! ## A227051: `1/(cos x - sin x sinh x)` is `≡ 3 (mod 10)` -/

/-- E.g.f. coefficients of `cos x - sin x sinh x`. -/
def fB (j : ℕ) : ℤ :=
  if j % 4 = 0 then 1 else if j % 4 = 2 then -1 - 2 * (-4) ^ (j / 4) else 0

/-- Hurwitz inverse of `fB`: e.g.f. `1/(cos x - sin x sinh x)`; `A227051(n) = gB (2n)`. -/
def gB : ℕ → ℤ
  | 0 => 1
  | n + 1 => -∑ k ∈ range (n + 1), ((n + 1).choose (k + 1) : ℤ) * fB (k + 1) * gB (n - k)
decreasing_by all_goals omega

theorem fB_zero : fB 0 = 1 := by simp [fB]

theorem gB_inv : hmul fB gB = hunit := by
  funext n
  rw [hmul_choose]
  cases n with
  | zero => simp [fB_zero, gB, hunit]
  | succ n =>
    rw [Finset.sum_range_succ']
    have hs : ∑ k ∈ range (n + 1), ((n + 1).choose (k + 1) : ℤ) * fB (k + 1) * gB (n + 1 - (k + 1)) =
        ∑ k ∈ range (n + 1), ((n + 1).choose (k + 1) : ℤ) * fB (k + 1) * gB (n - k) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show n + 1 - (k + 1) = n - k by omega]
    rw [hs]
    have hg : gB (n + 1) = -∑ k ∈ range (n + 1),
        ((n + 1).choose (k + 1) : ℤ) * fB (k + 1) * gB (n - k) := by rw [gB]
    simp only [Nat.choose_zero_right, Nat.cast_one, fB_zero, one_mul, Nat.sub_zero, hunit]
    rw [hg]; simp

theorem redB_inv (m : ℕ) : red m fB * red m gB = 1 := by
  rw [red_mul, gB_inv]
  funext n; simp [red, ofSeq, hunit, Hur.one_apply]

theorem fB_mod_five (j : ℕ) :
    (fB j : ZMod 5) = 1 ^ j + 1 ^ j + 4 ^ j + 4 ^ j + 2 ^ j + 3 ^ j := by
  obtain ⟨q, r, hr, rfl⟩ := decomp j
  have h3 : (4 * q + r) % 4 = r := by omega
  have h4 : (4 * q + r) / 4 = q := by omega
  have hp (t : ZMod 5) (ht : t ≠ 0) : t ^ (4 * q + r) = t ^ r := by
    rw [pow_add, pow_mul, pow_four_mod_five t ht, one_pow, one_mul]
  rw [hp 4 (by decide), hp 2 (by decide), hp 3 (by decide), one_pow]
  interval_cases r <;> simp only [fB, h3, h4] <;> push_cast <;>
    (try simp only [show ((-4 : ZMod 5)) = 1 by decide, one_pow, mul_one]) <;> decide

theorem redB_five : red 5 fB = E 1 + E 1 + E 4 + E 4 + E 2 + E 3 := by
  funext j
  simp only [Hur.add_apply]
  exact fB_mod_five j

theorem gB_mod_five_formula : red 5 gB = 3 + 4 * E 1 + 4 * E 4 := by
  have e (c d t : ZMod 5) (h : c + d = t) : E c * E d = E t := by rw [E_mul, h]
  have haa := e 1 1 2 (by decide)
  have hbb := e 4 4 3 (by decide)
  have hab := e 1 4 0 (by decide)
  have hac := e 1 2 3 (by decide)
  have had := e 1 3 4 (by decide)
  have hbc := e 4 2 1 (by decide)
  have hbd := e 4 3 2 (by decide)
  rw [E_zero] at hab
  have hH : red 5 fB * (3 + 4 * E 1 + 4 * E 4) = 1 := by
    rw [redB_five]
    linear_combination 8 * haa + 16 * hab + 4 * hac + 4 * had + 8 * hbb + 4 * hbc + 4 * hbd
      + (2 * E 1 + 2 * E 4 + 3 * E 2 + 3 * E 3 + 3) * five_eq_zero
  have hG := redB_inv 5
  calc red 5 gB = red 5 gB * (red 5 fB * (3 + 4 * E 1 + 4 * E 4)) := by rw [hH, mul_one]
    _ = (red 5 fB * red 5 gB) * (3 + 4 * E 1 + 4 * E 4) := by ring
    _ = _ := by rw [hG, one_mul]

theorem natCast_hur_apply {R : Type} [CommRing R] (c : ℕ) (n : ℕ) :
    ((c : Hur R)) n = if n = 0 then (c : R) else 0 := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.cast_succ, Hur.add_apply, ih, Hur.one_apply]
    split <;> simp

theorem natCast_mul_apply {R : Type} [CommRing R] (c : ℕ) (X : Hur R) (n : ℕ) :
    ((c : Hur R) * X) n = (c : R) * X n := by
  rw [show ((c : Hur R) * X) = c • X from (nsmul_eq_mul c X).symm]
  change c • X n = _
  rw [nsmul_eq_mul]

theorem gB_mod_five (n : ℕ) (hn : 0 < n) : (gB (2 * n) : ZMod 5) = 3 := by
  have h := congrFun gB_mod_five_formula (2 * n)
  change (gB (2 * n) : ZMod 5) = _ at h
  rw [h]
  have h3 : ((3 : Hur (ZMod 5))) = ((3 : ℕ) : Hur (ZMod 5)) := by norm_num
  have h4 : ((4 : Hur (ZMod 5))) = ((4 : ℕ) : Hur (ZMod 5)) := by norm_num
  rw [h3, h4, Hur.add_apply, Hur.add_apply, natCast_mul_apply, natCast_mul_apply, natCast_hur_apply]
  simp only [show 2 * n ≠ 0 by omega, if_false, E, ofSeq, one_pow, pow_mul]
  have : (4 : ZMod 5) ^ 2 = 1 := by decide
  rw [this, one_pow]
  decide

/-- `cosh` modulo 2. -/
def C2 : Hur (ZMod 2) := ofSeq fun n => if n % 2 = 0 then 1 else 0

theorem C2_sq : C2 * C2 = 1 := by
  apply eq_one_of_sh
  · rw [mul_apply_zero]; simp [C2, ofSeq]
  · rw [sh_mul, mul_comm C2 (sh C2)]
    funext n
    simp only [Hur.add_apply, Hur.zero_apply]
    generalize (sh C2 * C2) n = x
    revert x; decide

theorem redB_two : red 2 fB = C2 := by
  funext j
  obtain ⟨q, r, hr, rfl⟩ := decomp j
  have h3 : (4 * q + r) % 4 = r := by omega
  have h4 : (4 * q + r) / 4 = q := by omega
  have h2 : (4 * q + r) % 2 = r % 2 := by omega
  simp only [red, ofSeq, C2, fB, h3, h4, h2]
  interval_cases r <;> simp <;> push_cast <;> simp [show ((2 : ZMod 2)) = 0 by decide]

theorem gB_mod_two (n : ℕ) : (gB (2 * n) : ZMod 2) = 1 := by
  have hG : red 2 gB = C2 := by
    have h := redB_inv 2
    rw [redB_two] at h
    calc red 2 gB = red 2 gB * (C2 * C2) := by rw [C2_sq, mul_one]
      _ = (C2 * red 2 gB) * C2 := by ring
      _ = C2 := by rw [h, one_mul]
  have := congrFun hG (2 * n)
  change (gB (2 * n) : ZMod 2) = _ at this
  rw [this]; simp [C2, ofSeq]

/-- **A227051 (Hanna's conjecture):** `a(n) ≡ 3 (mod 10)` for `n > 0`. -/
theorem A227051_mod_ten (n : ℕ) (hn : 0 < n) : gB (2 * n) % 10 = 3 := by
  have h2 := gB_mod_two n
  have h5 := gB_mod_five n hn
  have d2 : (2 : ℤ) ∣ gB (2 * n) - 1 := by
    have : ((gB (2 * n) - 1 : ℤ) : ZMod 2) = 0 := by push_cast; rw [h2]; ring
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp this
  have d5 : (5 : ℤ) ∣ gB (2 * n) - 3 := by
    have : ((gB (2 * n) - 3 : ℤ) : ZMod 5) = 0 := by push_cast; rw [h5]; ring
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp this
  omega

#print axioms gB_inv
#print axioms A227051_mod_ten

#print axioms fco_succ
#print axioms g_ode
#print axioms hanna_sq
#print axioms hanna_mod_two
#print axioms hanna_mod_five
#print axioms hanna_mod_ten
#print axioms hanna_odd_formula
#print axioms hanna_odd_periodic

end APEX.PXP.HannaSqrt
