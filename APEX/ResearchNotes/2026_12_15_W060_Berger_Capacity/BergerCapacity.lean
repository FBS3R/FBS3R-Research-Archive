/-
  Berger-sphere distinguishability capacity (core Lean 4, no Mathlib, no axioms
  beyond the Lean kernel's standard ones).

  Context: W060 "Information as Dependently Reconstructible Distinguishability"
  (Zenodo 10.5281/zenodo.21157317), Theorem 4.2 (capacity of the round S³_R)
  and open problem OP3 ("capacity under reconstruction flow along Berger
  trajectories") / OP4 ("volume–area reconciliation").

  Spectral input (KNOWN, not formalised here; Tanno 1979, Bettiol–Piccione 2013):
  on the Berger sphere S³_{R,t} (Hopf fibres scaled by t, base S²(R/2) fixed)
  the scalar Laplacian has eigenvalues
      λ_{k,j} = [ k(k+2) + (t⁻² − 1)(k − 2j)² ] / R²,   k ≥ 0, 0 ≤ j ≤ k,
  each with multiplicity k+1.  For t ≤ 1 write t⁻² − 1 = a/d (a, d ∈ ℕ, d ≥ 1).
  The grain condition √λ ≤ 1/ε is   d·k(k+2) + a·(k−2j)² ≤ d·R²/ε²,
  and since the left side is an integer it is equivalent to ≤ L := ⌊d R²/ε²⌋.

  `cap d a L` is therefore exactly N_ε(S³_{R,t}) (given the known spectrum).
  Proved here, for every d ≥ 1, a, L:
    * `cap_round`     : a = 0 gives the W060 value M(M+1)(2M+1)/6;
    * `cap_antitone`  : capacity is non-increasing as the fibre shrinks (a ↑);
    * `cap_collapse`  : once a > L (fibre below the grain) the capacity equals
                        P², the capacity of the base S²(R/2) — area scaling;
    * `cap_sandwich`  : P² ≤ N_ε(S³_{R,t}) ≤ M(M+1)(2M+1)/6 for all t ≤ 1.
-/

namespace BergerCapacity

/-- `sumBelow f n = f 0 + … + f (n-1)`. -/
def sumBelow (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumBelow f n + f n

/-- `|k − 2j|`, the Hopf (fibre) quantum number of the mode (k, j). -/
def hopfQ (k j : Nat) : Nat := (k - 2 * j) + (2 * j - k)

/-- Indicator-weighted multiplicity of the mode (k, j) at grain level L. -/
def modeW (d a L k j : Nat) : Nat :=
  if d * (k * (k + 2)) + a * (hopfQ k j * hopfQ k j) ≤ L then k + 1 else 0

/-- Contribution of total degree k: sum over j = 0..k. -/
def level (d a L k : Nat) : Nat := sumBelow (modeW d a L k) (k + 1)

/-- Capacity, with the degree cut-off K (`capK`) and the canonical cut-off L+1. -/
def capK (d a L K : Nat) : Nat := sumBelow (level d a L) K
def cap (d a L : Nat) : Nat := capK d a L (L + 1)

/-! ### generic lemmas on `sumBelow` -/

theorem sumBelow_mono {f g : Nat → Nat} (h : ∀ k, f k ≤ g k) :
    ∀ n, sumBelow f n ≤ sumBelow g n
  | 0 => Nat.le_refl 0
  | n + 1 => Nat.add_le_add (sumBelow_mono h n) (h n)

theorem sumBelow_congr {f g : Nat → Nat} : ∀ n, (∀ k, k < n → f k = g k) →
    sumBelow f n = sumBelow g n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [sumBelow]
    rw [sumBelow_congr n (fun k hk => h k (by omega)), h n (by omega)]

theorem sumBelow_const (c : Nat) : ∀ n, sumBelow (fun _ => c) n = n * c
  | 0 => by simp [sumBelow]
  | n + 1 => by simp only [sumBelow]; rw [sumBelow_const c n, Nat.succ_mul]

/-- A sum over a down-closed indicator `k < M` truncates. -/
theorem sumBelow_trunc (g : Nat → Nat) (M : Nat) :
    ∀ N, M ≤ N → sumBelow (fun k => if k < M then g k else 0) N = sumBelow g M
  | 0, h => by
    have : M = 0 := by omega
    subst this; rfl
  | N + 1, h => by
    by_cases hM : M = N + 1
    · subst hM
      simp only [sumBelow]
      rw [sumBelow_congr N (g := g) (fun k hk => by simp; omega)]
      simp
    · simp only [sumBelow]
      rw [sumBelow_trunc g M N (by omega)]
      have : ¬ N < M := by omega
      simp [this]

/-- Extending the range by vanishing terms changes nothing. -/
theorem sumBelow_extend (f : Nat → Nat) (N : Nat) (h : ∀ k, N ≤ k → f k = 0) :
    ∀ n, sumBelow f (N + n) = sumBelow f N
  | 0 => rfl
  | n + 1 => by
    show sumBelow f (N + n) + f (N + n) = _
    rw [sumBelow_extend f N h n, h (N + n) (by omega)]; rfl

/-- Single-point sum. -/
theorem sumBelow_single (c v : Nat) :
    ∀ n, sumBelow (fun j => if j = c then v else 0) n = if c < n then v else 0
  | 0 => by simp [sumBelow]
  | n + 1 => by
    simp only [sumBelow]
    rw [sumBelow_single c v n]
    by_cases h1 : c < n
    · have : n ≠ c := by omega
      simp [h1, this]; omega
    · by_cases h2 : n = c
      · subst h2; simp
      · have : ¬ c < n + 1 := by omega
        simp [h1, h2, this]

/-- Pairing consecutive terms. -/
theorem sumBelow_pairs (g : Nat → Nat) :
    ∀ N, sumBelow g (2 * N) = sumBelow (fun l => g (2 * l) + g (2 * l + 1)) N
  | 0 => rfl
  | N + 1 => by
    have : 2 * (N + 1) = 2 * N + 1 + 1 := by omega
    rw [this]
    simp only [sumBelow]
    rw [sumBelow_pairs g N]; omega

/-- Sum of squares (closed form, multiplied out). -/
theorem six_sum_squares :
    ∀ M, 6 * sumBelow (fun k => (k + 1) * (k + 1)) M = M * (M + 1) * (2 * M + 1)
  | 0 => rfl
  | M + 1 => by
    simp only [sumBelow]
    rw [Nat.mul_add, six_sum_squares M]; grind

/-- Sum of odd numbers. -/
theorem sum_odds : ∀ P, sumBelow (fun l => 2 * l + 1) P = P * P
  | 0 => rfl
  | P + 1 => by simp only [sumBelow]; rw [sum_odds P]; grind

/-! ### cut-off is harmless -/

theorem le_mul_succ_succ (k : Nat) : k ≤ k * (k + 2) := by
  have := Nat.mul_le_mul_left k (show 1 ≤ k + 2 by omega); simpa using this

theorem level_vanish {d a L k : Nat} (hd : 1 ≤ d) (hk : L + 1 ≤ k) : level d a L k = 0 := by
  have hbig : L < d * (k * (k + 2)) := by
    have h1 := le_mul_succ_succ k
    have h2 : k * (k + 2) ≤ d * (k * (k + 2)) := by
      have := Nat.mul_le_mul_right (k * (k + 2)) hd; simpa using this
    omega
  unfold level
  rw [sumBelow_congr (g := fun _ => 0) (k + 1) (fun j _ => by
    unfold modeW; have : ¬ (d * (k * (k + 2)) + a * (hopfQ k j * hopfQ k j) ≤ L) := by omega
    simp [this])]
  rw [sumBelow_const]; simp

/-- Any cut-off K ≥ L+1 gives the same count (so `cap` is the full mode count). -/
theorem capK_stable {d a L K : Nat} (hd : 1 ≤ d) (hK : L + 1 ≤ K) : capK d a L K = cap d a L := by
  unfold capK cap
  have := sumBelow_extend (level d a L) (L + 1) (fun k hk => level_vanish hd hk) (K - (L + 1))
  rw [show L + 1 + (K - (L + 1)) = K by omega] at this
  exact this

/-! ### Theorem 1: monotonicity in the squashing parameter -/

theorem cap_antitone {d a a' L : Nat} (h : a ≤ a') : cap d a' L ≤ cap d a L := by
  unfold cap capK
  apply sumBelow_mono; intro k
  unfold level; apply sumBelow_mono; intro j
  unfold modeW
  have hm : a * (hopfQ k j * hopfQ k j) ≤ a' * (hopfQ k j * hopfQ k j) :=
    Nat.mul_le_mul_right _ h
  by_cases h' : d * (k * (k + 2)) + a' * (hopfQ k j * hopfQ k j) ≤ L
  · have : d * (k * (k + 2)) + a * (hopfQ k j * hopfQ k j) ≤ L := by omega
    simp [h', this]
  · simp [h']

/-! ### Theorem 2: the round sphere recovers W060, Thm 4.2 -/

theorem level_round (d L k : Nat) :
    level d 0 L k = if d * (k * (k + 2)) ≤ L then (k + 1) * (k + 1) else 0 := by
  unfold level modeW
  by_cases h : d * (k * (k + 2)) ≤ L
  · simp [h, sumBelow_const]
  · simp [h, sumBelow_const]

/-- `M` is characterised by `k < M ↔ d·k(k+2) ≤ L` (for d = 1: M = ⌊√(1+L)⌋). -/
theorem cap_round {d L M : Nat} (hd : 1 ≤ d) (hM : ∀ k, k < M ↔ d * (k * (k + 2)) ≤ L) :
    6 * cap d 0 L = M * (M + 1) * (2 * M + 1) := by
  have hML : M ≤ L + 1 := by
    rcases Nat.eq_zero_or_pos M with h0 | hpos
    · omega
    · have := (hM (M - 1)).1 (by omega)
      have h1 := le_mul_succ_succ (M - 1)
      have h2 : (M - 1) * (M - 1 + 2) ≤ d * ((M - 1) * (M - 1 + 2)) := by
        have := Nat.mul_le_mul_right ((M - 1) * (M - 1 + 2)) hd; simpa using this
      omega
  unfold cap capK
  rw [sumBelow_congr (g := fun k => if k < M then (k + 1) * (k + 1) else 0) (L + 1)
    (fun k _ => by rw [level_round]; by_cases h : k < M
                   · simp [h, (hM k).1 h]
                   · have : ¬ d * (k * (k + 2)) ≤ L := fun h' => h ((hM k).2 h')
                     simp [h, this])]
  rw [sumBelow_trunc _ M (L + 1) hML, six_sum_squares]

/-- Sanity checks quoted in W060 (R/ε = 1 → N = 1; R/ε = 2 → N = 5). -/
example : cap 1 0 1 = 1 := by decide
example : cap 1 0 4 = 5 := by decide

/-! ### Theorem 3: collapse below the grain gives the base S² capacity -/

theorem hopfQ_zero_iff (k j : Nat) : hopfQ k j = 0 ↔ k = 2 * j := by
  unfold hopfQ; omega

theorem level_collapse {d a L k : Nat} (ha : L < a) :
    level d a L k = if k % 2 = 0 ∧ d * (k * (k + 2)) ≤ L then k + 1 else 0 := by
  unfold level
  rw [sumBelow_congr (g := fun j => if j = k / 2 then
        (if k % 2 = 0 ∧ d * (k * (k + 2)) ≤ L then k + 1 else 0) else 0) (k + 1)
    (fun j _ => by
      unfold modeW
      by_cases hq : hopfQ k j = 0
      · have hk := (hopfQ_zero_iff k j).1 hq
        have hj : j = k / 2 := by omega
        have he : k % 2 = 0 := by omega
        have hq' : hopfQ k (k / 2) = 0 := by rw [← hj]; exact hq
        simp [hj, he, hq']
      · have hq1 : 1 ≤ hopfQ k j * hopfQ k j := Nat.mul_pos (by omega) (by omega)
        have : a ≤ a * (hopfQ k j * hopfQ k j) := by
          have := Nat.mul_le_mul_left a hq1; simpa using this
        have hn : ¬ (d * (k * (k + 2)) + a * (hopfQ k j * hopfQ k j) ≤ L) := by omega
        have hr : (if j = k / 2 then
            (if k % 2 = 0 ∧ d * (k * (k + 2)) ≤ L then k + 1 else 0) else 0) = 0 := by
          by_cases hj : j = k / 2
          · have he : ¬ (k % 2 = 0 ∧ d * (k * (k + 2)) ≤ L) := by
              intro ⟨he, _⟩; apply hq; rw [hopfQ_zero_iff]; omega
            simp [hj, he]
          · simp [hj]
        rw [hr]; simp [hn])]
  rw [sumBelow_single]
  have : k / 2 < k + 1 := by omega
  simp [this]

/-- Collapse theorem: if the squashing exceeds the grain level (a > L), the
capacity is P², the scalar capacity of the base S²(R/2) at the same grain
(its eigenvalues are 4l(l+1)/R² with multiplicity 2l+1). -/
theorem cap_collapse {d a L P : Nat} (hd : 1 ≤ d) (ha : L < a)
    (hP : ∀ l, l < P ↔ d * ((2 * l) * (2 * l + 2)) ≤ L) :
    cap d a L = P * P := by
  have hPL : P ≤ L + 1 := by
    rcases Nat.eq_zero_or_pos P with h0 | hpos
    · omega
    · have := (hP (P - 1)).1 (by omega)
      have h1 := le_mul_succ_succ (2 * (P - 1))
      have h2 : (2 * (P - 1)) * (2 * (P - 1) + 2) ≤ d * ((2 * (P - 1)) * (2 * (P - 1) + 2)) := by
        have := Nat.mul_le_mul_right ((2 * (P - 1)) * (2 * (P - 1) + 2)) hd; simpa using this
      omega
  rw [← capK_stable (K := 2 * (L + 1)) hd (by omega)]
  unfold capK
  rw [sumBelow_pairs]
  rw [sumBelow_congr (g := fun l => if l < P then 2 * l + 1 else 0) (L + 1) (fun l _ => by
    rw [level_collapse ha, level_collapse ha]
    have hodd : ¬ ((2 * l + 1) % 2 = 0 ∧ d * ((2 * l + 1) * (2 * l + 1 + 2)) ≤ L) := by omega
    by_cases h : l < P
    · have : (2 * l) % 2 = 0 ∧ d * ((2 * l) * (2 * l + 2)) ≤ L := ⟨by omega, (hP l).1 h⟩
      simp [this, h]
    · have : ¬ ((2 * l) % 2 = 0 ∧ d * ((2 * l) * (2 * l + 2)) ≤ L) :=
        fun h' => h ((hP l).2 h'.2)
      have hn : L < d * ((2 * l) * (2 * l + 2)) :=
        Nat.lt_of_not_le (fun h' => h ((hP l).2 h'))
      simp [h, hn])]
  rw [sumBelow_trunc _ P (L + 1) hPL, sum_odds]

/-- The base-S² condition in its familiar form 4·d·l(l+1) ≤ L. -/
theorem base_level_form (d l : Nat) : d * ((2 * l) * (2 * l + 2)) = 4 * d * (l * (l + 1)) := by
  grind

/-! ### Theorem 4: sandwich for every squashing t ≤ 1 -/

theorem cap_sandwich {d a L M P : Nat} (hd : 1 ≤ d)
    (hM : ∀ k, k < M ↔ d * (k * (k + 2)) ≤ L)
    (hP : ∀ l, l < P ↔ d * ((2 * l) * (2 * l + 2)) ≤ L) :
    P * P ≤ cap d a L ∧ 6 * cap d a L ≤ M * (M + 1) * (2 * M + 1) := by
  constructor
  · rw [← cap_collapse (a := a + L + 1) hd (by omega) hP]
    exact cap_antitone (by omega)
  · rw [← cap_round hd hM]
    exact Nat.mul_le_mul_left 6 (cap_antitone (Nat.zero_le a))

/-- Numerical illustration (d = 1, L = R²/ε² = 100): round 385, collapse 25. -/
example : cap 1 0 100 = 385 := by decide
example : cap 1 101 100 = 25 := by decide

/-! ### Theorem 3′: the exact collapse threshold

The capacity equals the base capacity P² **if and only if** L < 3d + a, i.e. iff the lowest
fibre-excited eigenvalue (k = 1, |k − 2j| = 1), namely (2 + t⁻²)/R², lies above the grain 1/ε².
In terms of t: collapse ⟺ t⁻² > R²/ε² − 2. (`cap_collapse` above is the special case a > L.) -/

theorem three_le_of_hopf {k j : Nat} (hj : j < k + 1) (hq : hopfQ k j ≠ 0) : 3 ≤ k * (k + 2) := by
  have hk : 1 ≤ k := by unfold hopfQ at hq; omega
  have := Nat.mul_le_mul hk (show 3 ≤ k + 2 by omega)
  simpa using this

theorem level_collapse3 {d a L k : Nat} (ha : L < 3 * d + a) :
    level d a L k = if k % 2 = 0 ∧ d * (k * (k + 2)) ≤ L then k + 1 else 0 := by
  unfold level
  rw [sumBelow_congr (g := fun j => if j = k / 2 then
        (if k % 2 = 0 ∧ d * (k * (k + 2)) ≤ L then k + 1 else 0) else 0) (k + 1)
    (fun j hjk => by
      unfold modeW
      by_cases hq : hopfQ k j = 0
      · have hk := (hopfQ_zero_iff k j).1 hq
        have hj : j = k / 2 := by omega
        have he : k % 2 = 0 := by omega
        have hq' : hopfQ k (k / 2) = 0 := by rw [← hj]; exact hq
        simp [hj, he, hq']
      · have hq1 : 1 ≤ hopfQ k j * hopfQ k j := Nat.mul_pos (by omega) (by omega)
        have h1 : a ≤ a * (hopfQ k j * hopfQ k j) := by
          have := Nat.mul_le_mul_left a hq1; simpa using this
        have h3 : d * 3 ≤ d * (k * (k + 2)) := Nat.mul_le_mul_left d (three_le_of_hopf hjk hq)
        have hn : ¬ (d * (k * (k + 2)) + a * (hopfQ k j * hopfQ k j) ≤ L) := by omega
        have hr : (if j = k / 2 then
            (if k % 2 = 0 ∧ d * (k * (k + 2)) ≤ L then k + 1 else 0) else 0) = 0 := by
          by_cases hj : j = k / 2
          · have he : ¬ (k % 2 = 0 ∧ d * (k * (k + 2)) ≤ L) := by
              intro ⟨he, _⟩; apply hq; rw [hopfQ_zero_iff]; omega
            simp [hj, he]
          · simp [hj]
        rw [hr]; simp [hn])]
  rw [sumBelow_single]
  have : k / 2 < k + 1 := by omega
  simp [this]

theorem cap_collapse3 {d a L P : Nat} (hd : 1 ≤ d) (ha : L < 3 * d + a)
    (hP : ∀ l, l < P ↔ d * ((2 * l) * (2 * l + 2)) ≤ L) :
    cap d a L = P * P := by
  have hPL : P ≤ L + 1 := by
    rcases Nat.eq_zero_or_pos P with h0 | hpos
    · omega
    · have := (hP (P - 1)).1 (by omega)
      have h1 := le_mul_succ_succ (2 * (P - 1))
      have h2 : (2 * (P - 1)) * (2 * (P - 1) + 2) ≤ d * ((2 * (P - 1)) * (2 * (P - 1) + 2)) := by
        have := Nat.mul_le_mul_right ((2 * (P - 1)) * (2 * (P - 1) + 2)) hd; simpa using this
      omega
  rw [← capK_stable (K := 2 * (L + 1)) hd (by omega)]
  unfold capK
  rw [sumBelow_pairs]
  rw [sumBelow_congr (g := fun l => if l < P then 2 * l + 1 else 0) (L + 1) (fun l _ => by
    rw [level_collapse3 ha, level_collapse3 ha]
    have hodd : ¬ ((2 * l + 1) % 2 = 0 ∧ d * ((2 * l + 1) * (2 * l + 1 + 2)) ≤ L) := by omega
    by_cases h : l < P
    · have : (2 * l) % 2 = 0 ∧ d * ((2 * l) * (2 * l + 2)) ≤ L := ⟨by omega, (hP l).1 h⟩
      simp [this, h]
    · have : ¬ ((2 * l) % 2 = 0 ∧ d * ((2 * l) * (2 * l + 2)) ≤ L) :=
        fun h' => h ((hP l).2 h'.2)
      have hn : L < d * ((2 * l) * (2 * l + 2)) :=
        Nat.lt_of_not_le (fun h' => h ((hP l).2 h'))
      simp [h, hn])]
  rw [sumBelow_trunc _ P (L + 1) hPL, sum_odds]

theorem sumBelow_strict {f g : Nat → Nat} (h : ∀ k, g k ≤ f k) {i c : Nat} (hi : g i + c ≤ f i) :
    ∀ n, i < n → sumBelow g n + c ≤ sumBelow f n
  | 0, h0 => absurd h0 (Nat.not_lt_zero _)
  | n + 1, hn => by
    simp only [sumBelow]
    by_cases hin : i = n
    · subst hin
      have := sumBelow_mono h i
      omega
    · have := sumBelow_strict h hi n (by omega)
      have := h n
      omega

theorem level_mono {d a a' L : Nat} (h : a ≤ a') (k : Nat) : level d a' L k ≤ level d a L k := by
  unfold level; apply sumBelow_mono; intro j
  unfold modeW
  have hm : a * (hopfQ k j * hopfQ k j) ≤ a' * (hopfQ k j * hopfQ k j) :=
    Nat.mul_le_mul_right _ h
  by_cases h' : d * (k * (k + 2)) + a' * (hopfQ k j * hopfQ k j) ≤ L
  · have : d * (k * (k + 2)) + a * (hopfQ k j * hopfQ k j) ≤ L := by omega
    simp [h', this]
  · simp [h']

/-- **Exact collapse threshold.** For every grain level L and squashing a/d:
the capacity equals the base capacity P² if and only if L < 3d + a.  Below the threshold
the capacity exceeds P² by at least 4 (the four k = 1 modes). -/
theorem cap_collapse_iff {d a L P : Nat} (hd : 1 ≤ d)
    (hP : ∀ l, l < P ↔ d * ((2 * l) * (2 * l + 2)) ≤ L) :
    cap d a L = P * P ↔ L < 3 * d + a := by
  constructor
  · intro hc
    apply Nat.lt_of_not_le
    intro hL
    have hbig : cap d (a + L + 1) L = P * P := cap_collapse3 hd (by omega) hP
    have hl1 : level d (a + L + 1) L 1 + 4 ≤ level d a L 1 := by
      rw [level_collapse3 (by omega)]
      have hq0 : hopfQ 1 0 = 1 := by decide
      have hq1 : hopfQ 1 1 = 1 := by decide
      have e3 : d * 3 + a ≤ L := by omega
      simp [level, sumBelow, modeW, hq0, hq1, e3]
    have hs := sumBelow_strict (f := level d a L) (g := level d (a + L + 1) L)
      (level_mono (by omega)) hl1 (L + 1) (by omega)
    unfold cap capK at hc hbig
    omega
  · intro h; exact cap_collapse3 hd h hP

/-- Numerical check of the threshold (d = 1, L = 100): collapse iff a ≥ 98. -/
example : cap 1 98 100 = 25 := by decide
example : cap 1 97 100 = 29 := by decide

end BergerCapacity
