/-
  A uniform Bekenstein-type bound for the conformal scalar field on the
  Einstein static universe S³_R × ℝ (core Lean 4, no Mathlib).

  Physical input (KNOWN, not formalised): the conformally coupled massless
  scalar on S³_R has single-particle frequencies ω_k = k·c/R, k = 1, 2, …,
  with degeneracy k² (e.g. Birrell–Davies, §5.2; Ford 1975).  A Fock state is
  an assignment of occupation numbers to modes, with energy ħ Σ occ·ω.
  In units ħc/R the energies are integers.

  `fock L n` counts occupation vectors on the mode list `L` (one entry per mode,
  value = frequency in units c/R) with total energy ≤ n.
  `modes N` is the conformal-scalar mode list with UV cut-off k ≤ N (the grain).

  Main theorem `fock_conformal_le`:  for every cut-off N and every n,
        #{Fock states with E ≤ n ħc/R}  ≤  4ⁿ.
  Hence S = ln # ≤ (ln 4)·E R/(ħc) ≈ 0.221 · 2π E R/(ħc): the Bekenstein bound
  S ≤ 2πER/(ħc) holds for this system with a constant 4.5 times smaller,
  uniformly in the cut-off.  Equivalently: log₂ # ≤ 2·E R/(ħc), i.e. every bit
  stored costs at least ħc/(2R) of energy.
-/

namespace FockBekenstein

/-- Number of occupation vectors on the modes `L` with total energy ≤ n. -/
def fock : List Nat → Nat → Nat
  | [], _ => 1
  | f :: r, n => fock r n + if _h : 1 ≤ f ∧ f ≤ n then fock (f :: r) (n - f) else 0
termination_by L n => (L.length, n)
decreasing_by
  · exact Prod.Lex.left _ _ (by simp)
  · exact Prod.Lex.right _ (by omega)

/-- `gsum h n L = Σ_{g ∈ L, 1 ≤ g ≤ n} h (n - g)`. -/
def gsum (h : Nat → Nat) (n : Nat) : List Nat → Nat
  | [] => 0
  | g :: r => (if 1 ≤ g ∧ g ≤ n then h (n - g) else 0) + gsum h n r

theorem fock_cons (f : Nat) (r : List Nat) (n : Nat) :
    fock (f :: r) n = fock r n + if 1 ≤ f ∧ f ≤ n then fock (f :: r) (n - f) else 0 := by
  rw [fock]; simp

theorem gsum_mono {h h' : Nat → Nat} {n : Nat} (H : ∀ m, m < n → h m ≤ h' m) :
    ∀ L, gsum h n L ≤ gsum h' n L
  | [] => Nat.le_refl 0
  | g :: r => by
    simp only [gsum]
    apply Nat.add_le_add _ (gsum_mono H r)
    by_cases hg : 1 ≤ g ∧ g ≤ n
    · simp [hg]; exact H _ (by omega)
    · simp [hg]

theorem fock_le_cons (f : Nat) (r : List Nat) (n : Nat) : fock r n ≤ fock (f :: r) n := by
  rw [fock_cons]; omega

/-- Key recursion: a nonempty Fock state has a "last added" quantum. -/
theorem fock_le_step : ∀ (L : List Nat) (n : Nat), fock L n ≤ 1 + gsum (fock L) n L
  | [], n => by simp [fock, gsum]
  | f :: r, n => by
    have ih := fock_le_step r n
    have hm : gsum (fock r) n r ≤ gsum (fock (f :: r)) n r :=
      gsum_mono (fun m _ => fock_le_cons f r m) r
    rw [fock_cons]; simp only [gsum]
    by_cases hf : 1 ≤ f ∧ f ≤ n
    · simp [hf]; omega
    · simp [hf]; omega

/-- Generic exponential bound. -/
theorem fock_le_pow (L : List Nat) (B : Nat)
    (hB : ∀ n, 1 + gsum (fun m => B ^ m) n L ≤ B ^ n) : ∀ n, fock L n ≤ B ^ n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    have h1 := fock_le_step L n
    have h2 : gsum (fock L) n L ≤ gsum (fun m => B ^ m) n L := gsum_mono (fun m hm => ih m hm) L
    have h3 := hB n
    omega

/-! ### the conformal-scalar spectrum on S³ -/

/-- Modes with frequency ≤ N: frequency k appears k² times. -/
def modes : Nat → List Nat
  | 0 => []
  | N + 1 => List.replicate ((N + 1) * (N + 1)) (N + 1) ++ modes N

theorem gsum_append (h : Nat → Nat) (n : Nat) :
    ∀ L L' : List Nat, gsum h n (L ++ L') = gsum h n L + gsum h n L'
  | [], L' => by simp [gsum]
  | g :: r, L' => by
    simp only [List.cons_append, gsum]; rw [gsum_append h n r L']; omega

theorem gsum_replicate (h : Nat → Nat) (n k : Nat) :
    ∀ c, gsum h n (List.replicate c k) = c * (if 1 ≤ k ∧ k ≤ n then h (n - k) else 0)
  | 0 => by simp [gsum]
  | c + 1 => by
    simp only [List.replicate_succ, gsum]; rw [gsum_replicate h n k c, Nat.succ_mul]; omega

/-- `V N n = Σ_{k=1}^{N} k² 4^{n-k}`. -/
def V (n : Nat) : Nat → Nat
  | 0 => 0
  | N + 1 => (N + 1) * (N + 1) * 4 ^ (n - (N + 1)) + V n N

theorem gsum_modes (n : Nat) : ∀ N, gsum (fun m => 4 ^ m) n (modes N) ≤ V n (min N n)
  | 0 => by simp [modes, gsum, V]
  | N + 1 => by
    simp only [modes]
    rw [gsum_append, gsum_replicate]
    have ih := gsum_modes n N
    by_cases hk : N + 1 ≤ n
    · have e1 : min (N + 1) n = N + 1 := by omega
      have e2 : min N n = N := by omega
      rw [e1]; rw [e2] at ih
      have : 1 ≤ N + 1 ∧ N + 1 ≤ n := ⟨by omega, hk⟩
      simp only [this, and_self, ite_true, V]; omega
    · have e1 : min (N + 1) n = n := by omega
      have e2 : min N n = n := by omega
      rw [e1]; rw [e2] at ih
      have : ¬ (1 ≤ N + 1 ∧ N + 1 ≤ n) := by omega
      simp only [this, ite_false, Nat.mul_zero, Nat.zero_add]; exact ih

/-- Shifting the exponent: for N ≤ n, V N (n+1) = 4 · V N n. -/
theorem V_shift (n : Nat) : ∀ N, N ≤ n → V (n + 1) N = 4 * V n N
  | 0, _ => rfl
  | N + 1, h => by
    simp only [V]
    rw [V_shift n N (by omega)]
    have : n + 1 - (N + 1) = (n - (N + 1)) + 1 := by omega
    rw [this, Nat.pow_succ]; grind

/-- Closed form: 27·Σ_{k=1}^{n} k² 4^{n-k} + 9n² + 24n + 20 = 20·4ⁿ. -/
theorem V_closed : ∀ n, 27 * V n n + 9 * (n * n) + 24 * n + 20 = 20 * 4 ^ n
  | 0 => rfl
  | n + 1 => by
    have ih := V_closed n
    have hs := V_shift n n (Nat.le_refl n)
    have : V (n + 1) (n + 1) = (n + 1) * (n + 1) * 4 ^ 0 + V (n + 1) n := by
      simp [V]
    rw [this, hs, Nat.pow_succ]; grind

/-- **Main theorem.** For every UV cut-off N and energy budget n·ħc/R, the
number of Fock states of the conformal scalar on S³_R is at most 4ⁿ. -/
theorem fock_conformal_le (N n : Nat) : fock (modes N) n ≤ 4 ^ n := by
  apply fock_le_pow
  intro n
  have h1 := gsum_modes n N
  have h2 : V n (min N n) ≤ V n n := by
    -- partial sums of nonnegative terms
    have mono : ∀ a b, a ≤ b → V n a ≤ V n b := by
      intro a b hab
      induction b with
      | zero => have : a = 0 := by omega
                subst this; exact Nat.le_refl _
      | succ b ihb =>
        by_cases h : a = b + 1
        · subst h; exact Nat.le_refl _
        · have := ihb (by omega); simp only [V]; omega
    exact mono _ _ (Nat.min_le_right N n)
  have h3 := V_closed n
  have h4 : 1 ≤ 4 ^ n := Nat.pow_pos (by omega)
  omega

/-- Information form: if 2ᵇ distinct Fock states fit under energy n·ħc/R then
b ≤ 2n, i.e. every stored bit costs at least ħc/(2R). -/
theorem bits_le_twice_energy (N n b : Nat) (h : 2 ^ b ≤ fock (modes N) n) : b ≤ 2 * n := by
  have h1 := fock_conformal_le N n
  have h2 : 2 ^ b ≤ 2 ^ (2 * n) := by
    have : (4 : Nat) ^ n = 2 ^ (2 * n) := by rw [Nat.pow_mul]
    omega
  exact (Nat.pow_le_pow_iff_right (by omega)).1 h2



/-! ## Part II. The sharp constant: sup_n ln F(n) / n = ln 61 / 4 -/

/-! ### structural lemmas -/

theorem fock_le_append : ∀ (h L : List Nat) (n : Nat), fock L n ≤ fock (h ++ L) n
  | [], _, _ => Nat.le_refl _
  | f :: h, L, n => Nat.le_trans (fock_le_append h L n) (fock_le_cons f (h ++ L) n)

theorem fock_append_big : ∀ (h L : List Nat) (n : Nat), (∀ g ∈ h, n < g) →
    fock (h ++ L) n = fock L n
  | [], _, _, _ => rfl
  | f :: h, L, n, H => by
    show fock (f :: (h ++ L)) n = _
    rw [fock_cons]
    have hf : ¬ (1 ≤ f ∧ f ≤ n) := by have := H f (by simp); omega
    simp only [hf, ite_false, Nat.add_zero]
    exact fock_append_big h L n (fun g hg => H g (by simp [hg]))

/-- Peeling only the modes of `h` ("high" modes). -/
theorem fock_le_step_high : ∀ (h L : List Nat) (n : Nat),
    fock (h ++ L) n ≤ fock L n + gsum (fock (h ++ L)) n h
  | [], L, n => by simp [gsum]
  | f :: h, L, n => by
    have ih := fock_le_step_high h L n
    have hm : gsum (fock (h ++ L)) n h ≤ gsum (fock (f :: (h ++ L))) n h :=
      gsum_mono (fun m _ => fock_le_cons f (h ++ L) m) h
    show fock (f :: (h ++ L)) n ≤ _
    rw [fock_cons]; simp only [List.cons_append, gsum]
    by_cases hf : 1 ≤ f ∧ f ≤ n
    · simp [hf]; omega
    · simp [hf]; omega

/-! ### product (generating-function) bound for a finite list, ratio q = 1/2 -/

def prodP : List Nat → Nat
  | [] => 1
  | f :: r => 2 ^ f * prodP r

def prodD : List Nat → Nat
  | [] => 1
  | f :: r => (2 ^ f - 1) * prodD r

/-- fock L n · Π(2^f − 1) ≤ Π 2^f · 2^n  (i.e. F ≤ Π (1 − 2^{-f})^{-1} · 2^n). -/
theorem fock_prod_bound : ∀ (L : List Nat) (n : Nat), fock L n * prodD L ≤ prodP L * 2 ^ n
  | [], n => by simp [fock, prodD, prodP]; exact Nat.one_le_two_pow
  | f :: r, n => by
    induction n using Nat.strongRecOn with
    | _ n ihn =>
      have ihr := fock_prod_bound r n
      have hpf : 1 ≤ 2 ^ f := Nat.one_le_two_pow
      rw [fock_cons]
      simp only [prodD, prodP]
      by_cases hf : 1 ≤ f ∧ f ≤ n
      · simp only [hf, and_self, ite_true]
        have h2 := ihn (n - f) (by omega)
        simp only [prodD, prodP] at h2
        -- second term: fock L (n-f) * D_L ≤ P_r * 2^f * 2^(n-f) = P_r * 2^n
        have hpow : 2 ^ f * 2 ^ (n - f) = 2 ^ n := by
          rw [← Nat.pow_add]; congr 1; omega
        have e1 : fock r n * ((2 ^ f - 1) * prodD r) = (fock r n * prodD r) * (2 ^ f - 1) := by
          rw [Nat.mul_comm (2 ^ f - 1), Nat.mul_assoc]
        have b1 : (fock r n * prodD r) * (2 ^ f - 1) ≤ (prodP r * 2 ^ n) * (2 ^ f - 1) :=
          Nat.mul_le_mul_right _ ihr
        have e2 : 2 ^ f * prodP r * 2 ^ (n - f) = prodP r * 2 ^ n := by
          rw [Nat.mul_comm (2 ^ f), Nat.mul_assoc, hpow]
        rw [e2] at h2
        have e3 : (prodP r * 2 ^ n) * (2 ^ f - 1) + prodP r * 2 ^ n = 2 ^ f * prodP r * 2 ^ n := by
          have : (2 ^ f - 1) + 1 = 2 ^ f := by omega
          calc (prodP r * 2 ^ n) * (2 ^ f - 1) + prodP r * 2 ^ n
              = (prodP r * 2 ^ n) * ((2 ^ f - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
            _ = 2 ^ f * prodP r * 2 ^ n := by rw [this]; grind
        rw [Nat.add_mul, e1]; omega
      · simp only [hf, ite_false, Nat.add_zero]
        have e1 : fock r n * ((2 ^ f - 1) * prodD r) = (fock r n * prodD r) * (2 ^ f - 1) := by
          rw [Nat.mul_comm (2 ^ f - 1), Nat.mul_assoc]
        rw [e1]
        calc (fock r n * prodD r) * (2 ^ f - 1) ≤ (prodP r * 2 ^ n) * (2 ^ f - 1) :=
              Nat.mul_le_mul_right _ ihr
          _ ≤ (prodP r * 2 ^ n) * 2 ^ f := Nat.mul_le_mul_left _ (by omega)
          _ = 2 ^ f * prodP r * 2 ^ n := by grind

/-! ### high modes: frequencies M < k ≤ N -/

def hiFrom (M : Nat) : Nat → List Nat
  | 0 => []
  | N + 1 => if M < N + 1 then List.replicate ((N + 1) * (N + 1)) (N + 1) ++ hiFrom M N else []

theorem modes_split (M : Nat) : ∀ N, M ≤ N → modes N = hiFrom M N ++ modes M
  | 0, h => by have : M = 0 := by omega
               subst this; rfl
  | N + 1, h => by
    by_cases hM : M = N + 1
    · subst hM; simp [hiFrom]
    · have : M < N + 1 := by omega
      simp only [modes, hiFrom, this, ite_true, List.append_assoc]
      rw [modes_split M N (by omega)]

theorem hiFrom_gt (M : Nat) : ∀ N, ∀ g ∈ hiFrom M N, M < g
  | 0 => by simp [hiFrom]
  | N + 1 => by
    intro g hg
    unfold hiFrom at hg
    by_cases h : M < N + 1
    · simp only [h, ite_true, List.mem_append] at hg
      rcases hg with hg | hg
      · rw [List.eq_of_mem_replicate hg]; exact h
      · exact hiFrom_gt M N g hg
    · simp [h] at hg

/-- tail sum `Tl n N = Σ_{k=21}^{N} k² 2^{n-k}` -/
def Tl (n : Nat) : Nat → Nat
  | 0 => 0
  | N + 1 => (if 20 < N + 1 then (N + 1) * (N + 1) * 2 ^ (n - (N + 1)) else 0) + Tl n N

theorem Tl_mono (n a : Nat) : ∀ b, a ≤ b → Tl n a ≤ Tl n b
  | 0, h => by have : a = 0 := by omega
               subst this; exact Nat.le_refl _
  | b + 1, h => by
    by_cases hab : a = b + 1
    · subst hab; exact Nat.le_refl _
    · have := Tl_mono n a b (by omega); simp only [Tl]; omega

theorem gsum_hi (n : Nat) : ∀ N, gsum (fun m => 2 ^ m) n (hiFrom 20 N) ≤ Tl n (min N n)
  | 0 => by simp [hiFrom, gsum, Tl]
  | N + 1 => by
    have ih := gsum_hi n N
    unfold hiFrom
    by_cases h20 : 20 < N + 1
    · simp only [h20, ite_true]
      rw [gsum_append, gsum_replicate]
      by_cases hk : N + 1 ≤ n
      · have e1 : min (N + 1) n = N + 1 := by omega
        have e2 : min N n = N := by omega
        rw [e1]; rw [e2] at ih
        have : 1 ≤ N + 1 ∧ N + 1 ≤ n := ⟨by omega, hk⟩
        simp only [this, and_self, ite_true, Tl, h20]; omega
      · have e1 : min (N + 1) n = n := by omega
        have e2 : min N n = n := by omega
        rw [e1]; rw [e2] at ih
        have : ¬ (1 ≤ N + 1 ∧ N + 1 ≤ n) := by omega
        simp only [this, ite_false, Nat.mul_zero, Nat.zero_add]; exact ih
    · simp only [h20, ite_false, gsum]; exact Nat.zero_le _

theorem Tl_shift (n : Nat) : ∀ N, N ≤ n → Tl (n + 1) N = 2 * Tl n N
  | 0, _ => rfl
  | N + 1, h => by
    simp only [Tl]
    rw [Tl_shift n N (by omega)]
    have : n + 1 - (N + 1) = (n - (N + 1)) + 1 := by omega
    rw [this, Nat.pow_succ]
    by_cases h20 : 20 < N + 1
    · simp only [h20, ite_true]; grind
    · simp only [h20, ite_false]; omega

theorem Tl_small (n : Nat) : ∀ N, N ≤ 20 → Tl n N = 0
  | 0, _ => rfl
  | N + 1, h => by
    simp only [Tl]; have : ¬ 20 < N + 1 := by omega
    simp only [this, ite_false, Nat.zero_add]; exact Tl_small n N (by omega)

/-- Closed form: Σ_{k=21}^{n} k² 2^{n-k} + n² + 4n + 6 = 486 · 2^{n-20}  (n ≥ 20). -/
theorem Tl_closed : ∀ j, Tl (20 + j) (20 + j) + (20 + j) * (20 + j) + 4 * (20 + j) + 6 = 486 * 2 ^ j
  | 0 => by rw [Tl_small _ _ (by omega)]
  | j + 1 => by
    have ih := Tl_closed j
    have hs := Tl_shift (20 + j) (20 + j) (Nat.le_refl _)
    have e : 20 + (j + 1) = (20 + j) + 1 := by omega
    rw [e]
    have : Tl (20 + j + 1) (20 + j + 1)
        = (20 + j + 1) * (20 + j + 1) * 2 ^ 0 + Tl (20 + j + 1) (20 + j) := by
      simp only [Tl]; have : 20 < 20 + j + 1 := by omega
      simp [this]
    rw [this, hs, Nat.pow_succ]; grind

theorem tail_small (N n : Nat) : 1000 * gsum (fun m => 2 ^ m) n (hiFrom 20 N) ≤ 2 ^ n := by
  have h1 := gsum_hi n N
  have h2 := Tl_mono n (min N n) n (Nat.min_le_right N n)
  by_cases hn : 20 ≤ n
  · obtain ⟨j, rfl⟩ : ∃ j, n = 20 + j := ⟨n - 20, by omega⟩
    have h3 := Tl_closed j
    have h4 : 2 ^ (20 + j) = 2 ^ 20 * 2 ^ j := Nat.pow_add 2 20 j
    have h5 : 1000 * (486 * 2 ^ j) ≤ 2 ^ 20 * 2 ^ j := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by decide)
    omega
  · have : Tl n n = 0 := Tl_small n n (by omega)
    have : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega

/-! ### the 20 lowest frequencies, exact product constant -/

set_option maxRecDepth 100000 in
/-- Π_{k ≤ 20} (1 − 2^{-k})^{-k²} ≤ 647.1  (kernel-checked integer arithmetic). -/
theorem low_const : 10 * prodP (modes 20) ≤ 6471 * prodD (modes 20) := by decide +kernel

set_option maxRecDepth 100000 in
theorem low_pos : 0 < prodD (modes 20) := by decide +kernel

theorem fock_low (n : Nat) : 10 * fock (modes 20) n ≤ 6471 * 2 ^ n := by
  have h := fock_prod_bound (modes 20) n
  have hc := low_const
  have hD := low_pos
  have : (10 * fock (modes 20) n) * prodD (modes 20) ≤ (6471 * 2 ^ n) * prodD (modes 20) := by
    calc (10 * fock (modes 20) n) * prodD (modes 20)
        = 10 * (fock (modes 20) n * prodD (modes 20)) := by rw [Nat.mul_assoc]
      _ ≤ 10 * (prodP (modes 20) * 2 ^ n) := Nat.mul_le_mul_left _ h
      _ = (10 * prodP (modes 20)) * 2 ^ n := by rw [Nat.mul_assoc]
      _ ≤ (6471 * prodD (modes 20)) * 2 ^ n := Nat.mul_le_mul_right _ hc
      _ = (6471 * 2 ^ n) * prodD (modes 20) := by grind
  exact Nat.le_of_mul_le_mul_right this hD

/-- **Uniform constant.** For every cut-off N ≥ 20: 9990·F(n) ≤ 6471000·2ⁿ (F ≤ 647.8·2ⁿ). -/
theorem fock_two_pow (N : Nat) (hN : 20 ≤ N) (n : Nat) :
    9990 * fock (modes N) n ≤ 6471000 * 2 ^ n := by
  rw [modes_split 20 N hN]
  induction n using Nat.strongRecOn with
  | _ n ih =>
    have h1 := fock_le_step_high (hiFrom 20 N) (modes 20) n
    have h2 : gsum (fock (hiFrom 20 N ++ modes 20)) n (hiFrom 20 N)
        ≤ gsum (fun m => 6471000 * 2 ^ m / 9990) n (hiFrom 20 N) :=
      gsum_mono (fun m hm => (Nat.le_div_iff_mul_le (by decide)).2
        (by rw [Nat.mul_comm]; exact ih m hm)) _
    have h3 : ∀ L : List Nat, 9990 * gsum (fun m => 6471000 * 2 ^ m / 9990) n L
        ≤ 6471000 * gsum (fun m => 2 ^ m) n L := by
      intro L
      induction L with
      | nil => simp [gsum]
      | cons g r ihL =>
        simp only [gsum]
        rw [Nat.mul_add, Nat.mul_add]
        apply Nat.add_le_add _ ihL
        by_cases hg : 1 ≤ g ∧ g ≤ n
        · simp only [hg, and_self, ite_true]
          exact Nat.mul_div_le _ _
        · simp [hg]
    have h4 := tail_small N n
    have h5 := fock_low n
    have h6 := h3 (hiFrom 20 N)
    have h7 : 9990 * gsum (fock (hiFrom 20 N ++ modes 20)) n (hiFrom 20 N)
        ≤ 9990 * gsum (fun m => 6471000 * 2 ^ m / 9990) n (hiFrom 20 N) :=
      Nat.mul_le_mul_left _ h2
    -- 9990 F ≤ 999·(10 F_low) + 9990·gsum ≤ 999·6471·2ⁿ + 6471000·gsum(2^·) ≤ 6471000·2ⁿ
    have h8 : 6471000 * (1000 * gsum (fun m => 2 ^ m) n (hiFrom 20 N)) ≤ 6471000 * 2 ^ n :=
      Nat.mul_le_mul_left _ h4
    omega

/-! ### exact values for n ≤ 19 by a verified dynamic programme -/

/-- reversed prefix `[v (k-1), …, v 0]` -/
def rp (v : Nat → Nat) : Nat → List Nat
  | 0 => []
  | k + 1 => v k :: rp v k

/-- segment `[w k, …, w (k+len-1)]` -/
def seg (w : Nat → Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | k, len + 1 => w k :: seg w (k + 1) len

def go (f : Nat) : List Nat → List Nat → List Nat
  | [], acc => acc
  | o :: os, acc => go f os ((o + if 1 ≤ f ∧ f ≤ acc.length then acc.getD (f - 1) 0 else 0) :: acc)

def compRow : List Nat → Nat → List Nat
  | [], m => rp (fun _ => 1) m
  | f :: r, m => go f (compRow r m).reverse []

theorem rp_length (v : Nat → Nat) : ∀ k, (rp v k).length = k
  | 0 => rfl
  | k + 1 => by simp [rp, rp_length v k]

theorem rp_getD (v : Nat → Nat) : ∀ k j, j < k → (rp v k).getD j 0 = v (k - 1 - j)
  | 0, j, h => by omega
  | k + 1, 0, _ => by simp [rp]
  | k + 1, j + 1, h => by
    simp only [rp, List.getD_cons_succ]
    rw [rp_getD v k j (by omega)]; congr 1; omega

theorem seg_snoc (w : Nat → Nat) : ∀ k len, seg w k (len + 1) = seg w k len ++ [w (k + len)]
  | k, 0 => by simp [seg]
  | k, len + 1 => by
    show w k :: seg w (k + 1) (len + 1) = w k :: (seg w (k + 1) len ++ [w (k + (len + 1))])
    rw [seg_snoc w (k + 1) len, show k + 1 + len = k + (len + 1) by omega]

theorem rp_reverse (w : Nat → Nat) : ∀ m, (rp w m).reverse = seg w 0 m
  | 0 => rfl
  | m + 1 => by simp only [rp, List.reverse_cons]; rw [rp_reverse w m, seg_snoc]; simp

theorem go_correct (f : Nat) (w v : Nat → Nat)
    (hv : ∀ i, v i = w i + if 1 ≤ f ∧ f ≤ i then v (i - f) else 0) :
    ∀ len k, go f (seg w k len) (rp v k) = rp v (k + len)
  | 0, k => rfl
  | len + 1, k => by
    simp only [seg, go]
    have : (w k + if 1 ≤ f ∧ f ≤ (rp v k).length then (rp v k).getD (f - 1) 0 else 0) = v k := by
      rw [hv k, rp_length]
      by_cases hf : 1 ≤ f ∧ f ≤ k
      · simp only [hf, and_self, ite_true]; rw [rp_getD v k (f - 1) (by omega)]; congr 2; omega
      · simp [hf]
    rw [this]
    show go f (seg w (k + 1) len) (rp v (k + 1)) = _
    rw [go_correct f w v hv len (k + 1)]; congr 1; omega

theorem compRow_correct : ∀ (L : List Nat) (m : Nat), compRow L m = rp (fock L) m
  | [], m => by simp only [compRow]; congr; funext i; simp [fock]
  | f :: r, m => by
    simp only [compRow]
    rw [compRow_correct r m, rp_reverse]
    have := go_correct f (fock r) (fock (f :: r)) (fun i => by rw [fock_cons]) m 0
    simp only [rp, Nat.zero_add] at this; exact this

set_option maxRecDepth 100000 in
theorem row19 : compRow (modes 19) 20 = [18660219, 8855485, 4163064, 1937897, 892356, 406310,
    182656, 81065, 35416, 15248, 6435, 2670, 1077, 428, 161 + 1, 61, 21, 7, 2, 1] := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem row19_ok : ∀ n, n < 20 →
    ([18660219, 8855485, 4163064, 1937897, 892356, 406310, 182656, 81065, 35416, 15248,
      6435, 2670, 1077, 428, 162, 61, 21, 7, 2, 1] : List Nat).getD (19 - n) 0 ^ 4 ≤ 61 ^ n := by
  decide +kernel

theorem fock19_small (n : Nat) (hn : n < 20) : fock (modes 19) n ^ 4 ≤ 61 ^ n := by
  have h := rp_getD (fock (modes 19)) 20 (19 - n) (by omega)
  rw [← compRow_correct, row19] at h
  have e : 20 - 1 - (19 - n) = n := by omega
  rw [e] at h
  rw [← h]; exact row19_ok n hn

theorem fock_eq_19 (N n : Nat) (hN : 19 ≤ N) (hn : n < 20) : fock (modes N) n = fock (modes 19) n := by
  rw [modes_split 19 N hN]
  exact fock_append_big _ _ _ (fun g hg => by have := hiFrom_gt 19 N g hg; omega)

theorem big_n : ∀ j, 6471000 ^ 4 * 16 ^ (20 + j) ≤ 9990 ^ 4 * 61 ^ (20 + j)
  | 0 => by decide +kernel
  | j + 1 => by
    have ih := big_n j
    have e : 20 + (j + 1) = (20 + j) + 1 := by omega
    rw [e, Nat.pow_succ, Nat.pow_succ]
    have := Nat.mul_le_mul ih (show 16 ≤ 61 by decide)
    rw [Nat.mul_assoc, Nat.mul_assoc] at this; exact this

/-- **Sharp Bekenstein-type bound.**  For every UV cut-off N and every energy budget
n·ħc/R, the number F of Fock states of the conformal scalar on S³_R satisfies F⁴ ≤ 61ⁿ,
i.e. ln F ≤ (ln 61 / 4)·E R/(ħc) ≈ 1.0277·E R/(ħc). -/
theorem fock_sharp (N n : Nat) : fock (modes N) n ^ 4 ≤ 61 ^ n := by
  by_cases hn : n < 20
  · by_cases hN : 19 ≤ N
    · rw [fock_eq_19 N n hN hn]; exact fock19_small n hn
    · obtain ⟨h, hh⟩ : ∃ h, modes 19 = h ++ modes N :=
        ⟨hiFrom N 19, modes_split N 19 (by omega)⟩
      have h1 : fock (modes N) n ≤ fock (modes 19) n := by rw [hh]; exact fock_le_append _ _ _
      exact Nat.le_trans (Nat.pow_le_pow_left h1 4) (fock19_small n hn)
  · obtain ⟨j, rfl⟩ : ∃ j, n = 20 + j := ⟨n - 20, by omega⟩
    have hF : fock (modes N) (20 + j) ≤ fock (modes (max N 20)) (20 + j) := by
      obtain ⟨h, hh⟩ : ∃ h, modes (max N 20) = h ++ modes N :=
        ⟨hiFrom N (max N 20), modes_split N _ (by omega)⟩
      rw [hh]; exact fock_le_append _ _ _
    have h1 := fock_two_pow (max N 20) (by omega) (20 + j)
    have h2 : (9990 * fock (modes N) (20 + j)) ^ 4 ≤ (6471000 * 2 ^ (20 + j)) ^ 4 :=
      Nat.pow_le_pow_left (Nat.le_trans (Nat.mul_le_mul_left _ hF) h1) 4
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (20 + j) 4, Nat.pow_mul] at h2
    have h3 := big_n j
    have h4 : 9990 ^ 4 * fock (modes N) (20 + j) ^ 4 ≤ 9990 ^ 4 * 61 ^ (20 + j) :=
      Nat.le_trans h2 (by simpa using h3)
    exact Nat.le_of_mul_le_mul_left h4 (by decide)

/-- The constant is attained: for every cut-off N ≥ 4, F(4) = 61, so F(4)⁴ = 61⁴. -/
theorem fock_four (N : Nat) (hN : 4 ≤ N) : fock (modes N) 4 = 61 := by
  have h19 : fock (modes 19) 4 = 61 := by
    have h := rp_getD (fock (modes 19)) 20 15 (by omega)
    rw [← compRow_correct, row19] at h
    simpa using h.symm
  by_cases hN' : 19 ≤ N
  · rw [fock_eq_19 N 4 hN' (by omega)]; exact h19
  · rw [← h19, modes_split N 19 (by omega)]
    exact (fock_append_big _ _ _ (fun g hg => by have := hiFrom_gt N 19 g hg; omega)).symm



/-! ## Part III. A universal law: any field with quadratically bounded spectral density -/

/-- `cnt k L` = number of modes of frequency exactly k in L. -/
def cnt (k : Nat) : List Nat → Nat
  | [] => 0
  | g :: r => (if g = k then 1 else 0) + cnt k r

/-- `wsum h n c m = Σ_{k=1}^{m} c k · h (n - k)` -/
def wsum (h : Nat → Nat) (n : Nat) (c : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => c (m + 1) * h (n - (m + 1)) + wsum h n c m

theorem wsum_add (h : Nat → Nat) (n : Nat) (c c' : Nat → Nat) :
    ∀ m, wsum h n (fun k => c k + c' k) m = wsum h n c m + wsum h n c' m
  | 0 => rfl
  | m + 1 => by simp only [wsum]; rw [wsum_add h n c c' m, Nat.add_mul]; omega

theorem wsum_single (h : Nat → Nat) (n g : Nat) :
    ∀ m, wsum h n (fun k => if g = k then 1 else 0) m = if 1 ≤ g ∧ g ≤ m then h (n - g) else 0
  | 0 => by simp [wsum]; omega
  | m + 1 => by
    simp only [wsum]; rw [wsum_single h n g m]
    by_cases hg : g = m + 1
    · subst hg; simp; intro hh; omega
    · simp only [hg, ite_false, Nat.zero_mul, Nat.zero_add]
      by_cases h1 : 1 ≤ g ∧ g ≤ m
      · have : 1 ≤ g ∧ g ≤ m + 1 := ⟨h1.1, by omega⟩
        simp [h1, this]
      · have : ¬ (1 ≤ g ∧ g ≤ m + 1) := by omega
        simp [h1, this]

/-- gsum regrouped by frequency. -/
theorem gsum_eq_wsum (h : Nat → Nat) (n : Nat) :
    ∀ L : List Nat, gsum h n L = wsum h n (fun k => cnt k L) n
  | [] => by
    simp only [gsum]
    have : ∀ m, wsum h n (fun k => cnt k []) m = 0 := by
      intro m; induction m with
      | zero => rfl
      | succ m ih => simp only [wsum, cnt, Nat.zero_mul, Nat.zero_add]; exact ih
    rw [this]
  | g :: r => by
    simp only [gsum, cnt]
    rw [wsum_add, wsum_single, gsum_eq_wsum h n r]

theorem wsum_mono (h : Nat → Nat) (n : Nat) {c c' : Nat → Nat} (H : ∀ k, c k ≤ c' k) :
    ∀ m, wsum h n c m ≤ wsum h n c' m
  | 0 => Nat.le_refl _
  | m + 1 => Nat.add_le_add (Nat.mul_le_mul_right _ (H _)) (wsum_mono h n H m)

/-- Σ_{k=1}^{m} D k² (4D)^{n-k} ≤ Dⁿ · Σ_{k=1}^{m} k² 4^{n-k}  for m ≤ n, D ≥ 1. -/
theorem wsum_scale (D n : Nat) (hD : 1 ≤ D) :
    ∀ m, m ≤ n → wsum (fun j => (4 * D) ^ j) n (fun k => D * (k * k)) m ≤ D ^ n * V n m
  | 0, _ => Nat.zero_le _
  | m + 1, hm => by
    simp only [wsum, V]
    have ih := wsum_scale D n hD m (by omega)
    have key : D * ((m + 1) * (m + 1)) * (4 * D) ^ (n - (m + 1))
        ≤ D ^ n * ((m + 1) * (m + 1) * 4 ^ (n - (m + 1))) := by
      have e : (4 * D) ^ (n - (m + 1)) = 4 ^ (n - (m + 1)) * D ^ (n - (m + 1)) := Nat.mul_pow 4 D _
      have hp : D * D ^ (n - (m + 1)) ≤ D ^ n := by
        have : D * D ^ (n - (m + 1)) = D ^ (n - (m + 1) + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [this]; exact Nat.pow_le_pow_right hD (by omega)
      rw [e]
      have := Nat.mul_le_mul_right ((m + 1) * (m + 1) * 4 ^ (n - (m + 1))) hp
      calc D * ((m + 1) * (m + 1)) * (4 ^ (n - (m + 1)) * D ^ (n - (m + 1)))
          = (D * D ^ (n - (m + 1))) * ((m + 1) * (m + 1) * 4 ^ (n - (m + 1))) := by grind
        _ ≤ D ^ n * ((m + 1) * (m + 1) * 4 ^ (n - (m + 1))) := this
    calc _ ≤ D ^ n * ((m + 1) * (m + 1) * 4 ^ (n - (m + 1))) + D ^ n * V n m :=
          Nat.add_le_add key ih
      _ = _ := (Nat.mul_add _ _ _).symm

/-- **Universal law.** Let a free bosonic field have single-particle frequencies that are
positive integer multiples of ω₀, with at most D·k² modes at frequency k·ω₀.  Then the number
of its Fock states with energy ≤ n·ħω₀ is at most (4D)ⁿ, whatever the field content, the
geometry or the cut-off. -/
theorem fock_universal (L : List Nat) (D : Nat) (hD : 1 ≤ D)
    (hdeg : ∀ k, cnt k L ≤ D * (k * k)) : ∀ n, fock L n ≤ (4 * D) ^ n := by
  apply fock_le_pow
  intro n
  rw [gsum_eq_wsum]
  have h1 := wsum_mono (fun j => (4 * D) ^ j) n hdeg n
  have h2 := wsum_scale D n hD n (Nat.le_refl n)
  have h3 := V_closed n
  have h4 : 1 + V n n ≤ 4 ^ n := by
    have : 1 ≤ 4 ^ n := Nat.pow_pos (by omega)
    omega
  have h5 : 1 ≤ D ^ n := Nat.pow_pos (by omega)
  calc 1 + wsum (fun j => (4 * D) ^ j) n (fun k => cnt k L) n
      ≤ D ^ n + D ^ n * V n n := Nat.add_le_add h5 (Nat.le_trans h1 h2)
    _ = D ^ n * (1 + V n n) := by rw [Nat.mul_add, Nat.mul_one]
    _ ≤ D ^ n * 4 ^ n := Nat.mul_le_mul_left _ h4
    _ = (4 * D) ^ n := by rw [Nat.mul_pow, Nat.mul_comm]

/-! ### lowering frequencies can only increase the count (justifies rounding real spectra down) -/

theorem fock_mono_n : ∀ (L : List Nat) (m n : Nat), m ≤ n → fock L m ≤ fock L n
  | [], _, _, _ => by simp [fock]
  | f :: r, m, n, h => by
    induction n using Nat.strongRecOn generalizing m with
    | _ n ihn =>
      rw [fock_cons f r m, fock_cons f r n]
      have h1 := fock_mono_n r m n h
      by_cases hf : 1 ≤ f ∧ f ≤ m
      · have hf' : 1 ≤ f ∧ f ≤ n := ⟨hf.1, by omega⟩
        simp only [hf, hf', and_self, ite_true]
        have : fock (f :: r) (m - f) ≤ fock (f :: r) (n - f) := by
          by_cases hmn : m = n
          · subst hmn; exact Nat.le_refl _
          · exact ihn (n - f) (by omega) (m - f) (by omega)
        omega
      · simp only [hf, ite_false, Nat.add_zero]
        exact Nat.le_trans h1 (Nat.le_add_right _ _)

/-- `Lower L' L`: same length, each frequency of L' is ≥ 1 and ≤ the matching one of L. -/
def Lower : List Nat → List Nat → Prop
  | [], [] => True
  | f' :: r', f :: r => (1 ≤ f' ∧ f' ≤ f) ∧ Lower r' r
  | _, _ => False

/-- Pointwise lower frequencies (all ≥ 1) give at least as many states. -/
theorem fock_lower : ∀ (L L' : List Nat), Lower L' L → ∀ n, fock L n ≤ fock L' n
  | [], [], _, n => Nat.le_refl _
  | [], _ :: _, h, _ => False.elim h
  | _ :: _, [], h, _ => False.elim h
  | f :: r, f' :: r', h, n => by
    obtain ⟨hff, hrr⟩ := h
    induction n using Nat.strongRecOn with
    | _ n ihn =>
        rw [fock_cons f r n, fock_cons f' r' n]
        have h1 := fock_lower r r' hrr n
        by_cases hf : 1 ≤ f ∧ f ≤ n
        · have hf' : 1 ≤ f' ∧ f' ≤ n := ⟨hff.1, by omega⟩
          simp only [hf, hf', and_self, ite_true]
          have a := ihn (n - f) (by omega)
          have b := fock_mono_n (f' :: r') (n - f) (n - f') (by omega)
          omega
        · simp only [hf, ite_false, Nat.add_zero]
          exact Nat.le_trans h1 (Nat.le_add_right _ _)



/-! ## Part IV. Semantics: `fock` counts occupation vectors; generating-function identity -/

/-- `sumTo g m = g 0 + … + g (m-1)` -/
def sumTo (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => sumTo g m + g m

theorem sumTo_shift (g : Nat → Nat) : ∀ m, sumTo g (m + 1) = g 0 + sumTo (fun j => g (j + 1)) m
  | 0 => by simp [sumTo]
  | m + 1 => by
    show sumTo g (m + 1) + g (m + 1) = g 0 + (sumTo (fun j => g (j + 1)) m + g (m + 1))
    rw [sumTo_shift g m]; omega

/-- **Generating-function identity** (cumulative form of multiplying by 1/(1−x^f)):
fock (f :: r) n = Σ_{j=0}^{⌊n/f⌋} fock r (n − j f), for every frequency f ≥ 1. -/
theorem fock_gf (f : Nat) (hf : 1 ≤ f) (r : List Nat) :
    ∀ n, fock (f :: r) n = sumTo (fun j => fock r (n - j * f)) (n / f + 1) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [fock_cons, sumTo_shift]
    simp only [Nat.zero_mul, Nat.sub_zero]
    by_cases hn : f ≤ n
    · have h1 : 1 ≤ f ∧ f ≤ n := ⟨hf, hn⟩
      simp only [h1, and_self, ite_true]
      rw [ih (n - f) (by omega)]
      have hq : (n - f) / f + 1 = n / f := by
        have := Nat.add_div_right (n - f) (show 0 < f by omega)
        rw [Nat.sub_add_cancel hn] at this; omega
      rw [hq]
      congr 1
      have : ∀ m, sumTo (fun j => fock r (n - f - j * f)) m
          = sumTo (fun j => fock r (n - (j + 1) * f)) m := by
        intro m; induction m with
        | zero => rfl
        | succ m ihm =>
          simp only [sumTo]; rw [ihm]; congr 2; rw [Nat.succ_mul]; omega
      rw [this]
    · have h1 : ¬ (1 ≤ f ∧ f ≤ n) := by omega
      simp only [h1, ite_false, Nat.add_zero]
      have : n / f = 0 := Nat.div_eq_of_lt (by omega)
      rw [this]; rfl

/-- energy of an occupation vector `v` on the mode list `L` -/
def energy : List Nat → List Nat → Nat
  | f :: r, j :: v => j * f + energy r v
  | _, _ => 0

/-- explicit list of all occupation vectors with energy ≤ n -/
def vecs : List Nat → Nat → List (List Nat)
  | [], _ => [[]]
  | f :: r, n => (List.range (n / f + 1)).flatMap (fun j => (vecs r (n - j * f)).map (fun v => j :: v))

theorem sum_range_eq (g : Nat → Nat) : ∀ m, ((List.range m).map g).sum = sumTo g m
  | 0 => rfl
  | m + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_range_eq g m]; simp [sumTo]

/-- `fock` is the number of occupation vectors. -/
theorem length_vecs : ∀ (L : List Nat), (∀ f ∈ L, 1 ≤ f) → ∀ n, (vecs L n).length = fock L n
  | [], _, n => by simp [vecs, fock]
  | f :: r, h, n => by
    have hf : 1 ≤ f := h f (by simp)
    have hr : ∀ g ∈ r, 1 ≤ g := fun g hg => h g (by simp [hg])
    simp only [vecs, List.length_flatMap, List.length_map]
    rw [fock_gf f hf r n]
    have : (fun j => (vecs r (n - j * f)).length) = (fun j => fock r (n - j * f)) := by
      funext j; exact length_vecs r hr _
    rw [this, sum_range_eq]

/-- Every listed vector has the right length and energy ≤ n, and every such vector is listed. -/
theorem mem_vecs : ∀ (L : List Nat), (∀ f ∈ L, 1 ≤ f) → ∀ n v,
    v ∈ vecs L n ↔ (v.length = L.length ∧ energy L v ≤ n)
  | [], _, n, v => by
    cases v with
    | nil => simp [vecs, energy]
    | cons j v => simp [vecs]
  | f :: r, h, n, v => by
    have hf : 1 ≤ f := h f (by simp)
    have hr : ∀ g ∈ r, 1 ≤ g := fun g hg => h g (by simp [hg])
    simp only [vecs, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨j, hj, w, hw, rfl⟩
      have := (mem_vecs r hr _ w).1 hw
      have hjf : j * f ≤ n := by
        have h2 : j ≤ n / f := by omega
        have := Nat.mul_le_mul_right f h2
        exact Nat.le_trans this (Nat.div_mul_le_self n f)
      simp only [List.length_cons, energy]
      exact ⟨by omega, by omega⟩
    · intro hv
      cases v with
      | nil => simp at hv
      | cons j w =>
        simp only [List.length_cons, energy] at hv
        have hjf : j * f ≤ n := by omega
        refine ⟨j, ?_, w, (mem_vecs r hr _ w).2 ⟨by omega, by omega⟩, rfl⟩
        have : j ≤ n / f := (Nat.le_div_iff_mul_le (by omega)).2 hjf
        omega

theorem nodup_flatMap_heads (g : Nat → List (List Nat)) (hg : ∀ j, (g j).Nodup) :
    ∀ l : List Nat, l.Nodup → (l.flatMap (fun j => (g j).map (fun v => j :: v))).Nodup
  | [], _ => List.nodup_nil
  | j :: l, hl => by
    rw [List.flatMap_cons, List.nodup_append]
    have hl' := List.nodup_cons.1 hl
    refine ⟨?_, nodup_flatMap_heads g hg l hl'.2, ?_⟩
    · exact List.Pairwise.map _ (fun a b hab h => hab (List.cons.inj h).2) (hg j)
    · intro a ha b hb hab
      obtain ⟨w, _, rfl⟩ := List.mem_map.1 ha
      obtain ⟨i, hi, hb'⟩ := List.mem_flatMap.1 hb
      obtain ⟨u, _, rfl⟩ := List.mem_map.1 hb'
      have : j = i := (List.cons.inj hab).1
      subst this; exact hl'.1 hi

/-- No occupation vector is listed twice. -/
theorem nodup_vecs : ∀ (L : List Nat) n, (vecs L n).Nodup
  | [], _ => by simp [vecs]
  | f :: r, n => nodup_flatMap_heads _ (fun j => nodup_vecs r _) _ List.nodup_range


/-! ## Part V. Permutation invariance, class domination, and the optimal constant κ(D) -/

/-- indicator-extended sum -/
theorem sumTo_ind (g : Nat → Nat) (a n : Nat) (ha : 1 ≤ a) :
    sumTo g (n / a + 1) = sumTo (fun i => if i * a ≤ n then g i else 0) (n + 1) := by
  have key : ∀ M, n / a + 1 ≤ M → sumTo (fun i => if i * a ≤ n then g i else 0) M = sumTo g (n / a + 1) := by
    intro M hM
    induction M with
    | zero => exact absurd hM (Nat.not_succ_le_zero _)
    | succ M ih =>
      by_cases hM' : n / a + 1 = M + 1
      · have hMe : M = n / a := by omega
        subst hMe
        simp only [sumTo]
        have hlt : n / a * a ≤ n := Nat.div_mul_le_self n a
        have : ∀ m, m ≤ n / a → sumTo (fun i => if i * a ≤ n then g i else 0) m = sumTo g m := by
          intro m hm; induction m with
          | zero => rfl
          | succ m ihm =>
            simp only [sumTo]; rw [ihm (by omega)]
            have : m * a ≤ n := Nat.le_trans (Nat.mul_le_mul_right a (by omega)) hlt
            simp [this]
        rw [this _ (Nat.le_refl _)]; simp [hlt]
      · have hs : sumTo (fun i => if i * a ≤ n then g i else 0) (M + 1)
            = sumTo (fun i => if i * a ≤ n then g i else 0) M + (if M * a ≤ n then g M else 0) := rfl
        rw [hs, ih (by omega)]
        have : ¬ (M * a ≤ n) := by
          intro h
          have : M ≤ n / a := (Nat.le_div_iff_mul_le (by omega)).2 h
          omega
        simp [this]
  exact (key (n + 1) (by
    have : n / a ≤ n := Nat.div_le_self n a
    omega)).symm

theorem sumTo_congr {g h : Nat → Nat} : ∀ m, (∀ i, i < m → g i = h i) → sumTo g m = sumTo h m
  | 0, _ => rfl
  | m + 1, H => by simp only [sumTo]; rw [sumTo_congr m (fun i hi => H i (by omega)), H m (by omega)]

theorem sumTo_add (g h : Nat → Nat) : ∀ m, sumTo (fun i => g i + h i) m = sumTo g m + sumTo h m
  | 0 => rfl
  | m + 1 => by simp only [sumTo]; rw [sumTo_add g h m]; omega

theorem sumTo_comm (G : Nat → Nat → Nat) : ∀ m k,
    sumTo (fun i => sumTo (fun j => G i j) k) m = sumTo (fun j => sumTo (fun i => G i j) m) k
  | 0, k => by
    simp only [sumTo]
    have : ∀ k, sumTo (fun _ => 0) k = 0 := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => simp [sumTo, ih]
    rw [this]
  | m + 1, k => by
    simp only [sumTo]
    rw [sumTo_comm G m k, ← sumTo_add]

/-- adjacent modes commute -/
theorem fock_swap (a b : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) (r : List Nat) (n : Nat) :
    fock (a :: b :: r) n = fock (b :: a :: r) n := by
  have expand : ∀ (x y : Nat), 1 ≤ x → 1 ≤ y → fock (x :: y :: r) n =
      sumTo (fun i => sumTo (fun j =>
        if i * x + j * y ≤ n then fock r (n - i * x - j * y) else 0) (n + 1)) (n + 1) := by
    intro x y hx hy
    rw [fock_gf x hx, sumTo_ind _ x n hx]
    apply sumTo_congr; intro i _
    by_cases hi : i * x ≤ n
    · simp only [hi, ite_true]
      rw [fock_gf y hy, sumTo_ind _ y _ hy]
      have hle : n - i * x + 1 ≤ n + 1 := by omega
      -- extend inner range from n - i x + 1 to n + 1 by zeros
      have ext : ∀ M, n - i * x + 1 ≤ M →
          sumTo (fun j => if i * x + j * y ≤ n then fock r (n - i * x - j * y) else 0) M
          = sumTo (fun j => if j * y ≤ n - i * x then fock r (n - i * x - j * y) else 0) (n - i * x + 1) := by
        intro M hM
        induction M with
        | zero => exact absurd hM (Nat.not_succ_le_zero _)
        | succ M ih =>
          by_cases hMe : n - i * x + 1 = M + 1
          · have : M = n - i * x := by omega
            subst this
            apply sumTo_congr; intro j _
            have : (i * x + j * y ≤ n) ↔ (j * y ≤ n - i * x) := by omega
            simp only [this]
          · have hs : sumTo (fun j => if i * x + j * y ≤ n then fock r (n - i * x - j * y) else 0) (M + 1)
                = sumTo (fun j => if i * x + j * y ≤ n then fock r (n - i * x - j * y) else 0) M
                  + (if i * x + M * y ≤ n then fock r (n - i * x - M * y) else 0) := rfl
            rw [hs, ih (by omega)]
            have : ¬ (i * x + M * y ≤ n) := by
              have : 1 * M ≤ M * y := by rw [Nat.one_mul]; exact Nat.le_mul_of_pos_right M (by omega)
              omega
            simp [this]
      exact (ext (n + 1) hle).symm
    · simp only [hi, ite_false]
      have : ∀ M, sumTo (fun j => if i * x + j * y ≤ n then fock r (n - i * x - j * y) else 0) M = 0 := by
        intro M; induction M with
        | zero => rfl
        | succ M ih => simp only [sumTo, ih]; have : ¬ (i * x + M * y ≤ n) := by omega
                       simp [this]
      rw [this]
  rw [expand a b ha hb, expand b a hb ha, sumTo_comm]
  apply sumTo_congr; intro j _; apply sumTo_congr; intro i _
  have e1 : (i * a + j * b ≤ n) ↔ (j * b + i * a ≤ n) := by omega
  have e2 : n - i * a - j * b = n - j * b - i * a := by omega
  simp only [e1, e2]

/-- tail monotonicity -/
theorem fock_tail_mono (f : Nat) {r r' : List Nat} (h : ∀ m, fock r m ≤ fock r' m) :
    ∀ n, fock (f :: r) n ≤ fock (f :: r') n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [fock_cons f r n, fock_cons f r' n]
    by_cases hf : 1 ≤ f ∧ f ≤ n
    · simp only [hf, and_self, ite_true]
      have := ih (n - f) (by omega); have := h n; omega
    · simp only [hf, ite_false, Nat.add_zero]; exact h n

/-- moving a mode to the front does not change the count -/
theorem fock_move (f : Nat) (hf : 1 ≤ f) : ∀ (A B : List Nat), (∀ g ∈ A, 1 ≤ g) →
    ∀ n, fock (A ++ f :: B) n = fock (f :: (A ++ B)) n
  | [], B, _, n => rfl
  | a :: A, B, hA, n => by
    have ha : 1 ≤ a := hA a (by simp)
    show fock (a :: (A ++ f :: B)) n = fock (f :: a :: (A ++ B)) n
    rw [fock_swap f a hf ha]
    have h1 : ∀ m, fock (A ++ f :: B) m = fock (f :: (A ++ B)) m :=
      fock_move f hf A B (fun g hg => hA g (by simp [hg]))
    have le1 := fock_tail_mono a (r := A ++ f :: B) (r' := f :: (A ++ B)) (fun m => Nat.le_of_eq (h1 m)) n
    have le2 := fock_tail_mono a (r := f :: (A ++ B)) (r' := A ++ f :: B) (fun m => Nat.le_of_eq (h1 m).symm) n
    omega

theorem cnt_append (k : Nat) : ∀ A B : List Nat, cnt k (A ++ B) = cnt k A + cnt k B
  | [], B => by simp [cnt]
  | a :: A, B => by simp only [List.cons_append, cnt]; rw [cnt_append k A B]; omega

theorem cnt_pos_mem : ∀ (k : Nat) (L : List Nat), 1 ≤ cnt k L → k ∈ L
  | _, [], h => by simp [cnt] at h
  | k, a :: L, h => by
    simp only [cnt] at h
    by_cases hak : a = k
    · subst hak; simp
    · simp only [hak, ite_false, Nat.zero_add] at h
      exact List.mem_cons_of_mem a (cnt_pos_mem k L h)

/-- **Domination.** If every frequency occurs in L at most as often as in L', then L has at
most as many Fock states (all frequencies ≥ 1). -/
theorem fock_dominated : ∀ (L L' : List Nat), (∀ g ∈ L', 1 ≤ g) →
    (∀ k, cnt k L ≤ cnt k L') → ∀ n, fock L n ≤ fock L' n
  | [], L', _, _, n => by
    induction L' with
    | nil => exact Nat.le_refl _
    | cons g r ih =>
      have : fock [] n ≤ fock r n := by
        have := ih (by intro x hx; simp_all) (by intro k; simp [cnt]); exact this
      exact Nat.le_trans this (fock_le_cons g r n)
  | f :: r, L', hL', hc, n => by
    have hfc : 1 ≤ cnt f L' := by have := hc f; simp [cnt] at this; omega
    obtain ⟨A, B, rfl⟩ := List.append_of_mem (cnt_pos_mem f L' hfc)
    have hA : ∀ g ∈ A, 1 ≤ g := fun g hg => hL' g (by simp [hg])
    have hf : 1 ≤ f := hL' f (by simp)
    rw [fock_move f hf A B hA]
    apply fock_tail_mono
    intro m
    apply fock_dominated r (A ++ B) (fun g hg => hL' g (by
      rcases List.mem_append.1 hg with h | h
      · simp [h]
      · simp [h]))
    intro k
    have := hc k
    rw [cnt_append] at this ⊢
    simp only [cnt] at this
    split at this <;> omega

/-! ### the extremal list of the class D -/

def modesD (D : Nat) : Nat → List Nat
  | 0 => []
  | N + 1 => List.replicate (D * ((N + 1) * (N + 1))) (N + 1) ++ modesD D N

theorem cnt_replicate (k : Nat) (c f : Nat) : cnt k (List.replicate c f) = if f = k then c else 0 := by
  induction c with
  | zero => simp [cnt]
  | succ c ih => simp only [List.replicate_succ, cnt, ih]; by_cases h : f = k <;> simp [h]; omega

theorem cnt_modesD (D k : Nat) : ∀ N, cnt k (modesD D N) = if 1 ≤ k ∧ k ≤ N then D * (k * k) else 0
  | 0 => by simp [modesD, cnt]; omega
  | N + 1 => by
    simp only [modesD, cnt_append, cnt_replicate, cnt_modesD D k N]
    by_cases h : N + 1 = k
    · subst h; simp; intro hh; omega
    · by_cases h2 : 1 ≤ k ∧ k ≤ N
      · have : 1 ≤ k ∧ k ≤ N + 1 := ⟨h2.1, by omega⟩
        simp [h, h2, this]
      · have : ¬ (1 ≤ k ∧ k ≤ N + 1) := by omega
        simp [h, h2, this]

theorem modesD_pos (D : Nat) : ∀ N, ∀ g ∈ modesD D N, 1 ≤ g
  | 0 => by simp [modesD]
  | N + 1 => by
    intro g hg
    simp only [modesD, List.mem_append] at hg
    rcases hg with hg | hg
    · rw [List.eq_of_mem_replicate hg]; omega
    · exact modesD_pos D N g hg

theorem modes_eq_modesD1 : ∀ N, modes N = modesD 1 N
  | 0 => rfl
  | N + 1 => by simp only [modes, modesD, Nat.one_mul]; rw [modes_eq_modesD1 N]

/-- The class `D`: all frequencies ≥ 1 and at most D·k² modes at frequency k.  Every
member is dominated by the extremal list `modesD D N` once N bounds its frequencies. -/
theorem class_dominated (D N : Nat) (L : List Nat) (hpos : ∀ g ∈ L, 1 ≤ g)
    (hN : ∀ g ∈ L, g ≤ N) (hdeg : ∀ k, cnt k L ≤ D * (k * k)) :
    ∀ n, fock L n ≤ fock (modesD D N) n := by
  apply fock_dominated L _ (modesD_pos D N)
  intro k
  rw [cnt_modesD]
  by_cases hk : 1 ≤ k ∧ k ≤ N
  · simp [hk, hdeg k]
  · simp only [hk, ite_false]
    have : ∀ L : List Nat, (∀ g ∈ L, 1 ≤ g) → (∀ g ∈ L, g ≤ N) → cnt k L = 0 := by
      intro L h1 h2; induction L with
      | nil => rfl
      | cons g r ih =>
        simp only [cnt]
        have : g ≠ k := by have := h1 g (by simp); have := h2 g (by simp); omega
        simp only [this, ite_false, Nat.zero_add]
        exact ih (fun x hx => h1 x (by simp [hx])) (fun x hx => h2 x (by simp [hx]))
    exact Nat.le_of_eq (this L hpos hN)


/-! ## Part VI. Optimal constant κ(D) for the class D (D = 2, …, 9) -/

def hiD (D M : Nat) : Nat → List Nat
  | 0 => []
  | N + 1 => if M < N + 1 then List.replicate (D * ((N + 1) * (N + 1))) (N + 1) ++ hiD D M N else []

theorem modesD_split (D M : Nat) : ∀ N, M ≤ N → modesD D N = hiD D M N ++ modesD D M
  | 0, h => by
    have : M = 0 := by omega
    subst this; rfl
  | N + 1, h => by
    by_cases hM : M = N + 1
    · subst hM; simp [hiD]
    · have : M < N + 1 := by omega
      simp only [modesD, hiD, this, ite_true, List.append_assoc]
      rw [modesD_split D M N (by omega)]

theorem hiD_gt (D M : Nat) : ∀ N, ∀ g ∈ hiD D M N, M < g
  | 0 => by simp [hiD]
  | N + 1 => by
    intro g hg
    unfold hiD at hg
    by_cases h : M < N + 1
    · simp only [h, ite_true, List.mem_append] at hg
      rcases hg with hg | hg
      · rw [List.eq_of_mem_replicate hg]; exact h
      · exact hiD_gt D M N g hg
    · simp [h] at hg

def prodPb (b : Nat) : List Nat → Nat
  | [] => 1
  | f :: r => b ^ f * prodPb b r

def prodDb (b : Nat) : List Nat → Nat
  | [] => 1
  | f :: r => (b ^ f - 1) * prodDb b r

theorem fock_prod_bound_b (b : Nat) (hb : 1 ≤ b) :
    ∀ (L : List Nat) (n : Nat), fock L n * prodDb b L ≤ prodPb b L * b ^ n
  | [], n => by simp [fock, prodDb, prodPb]; exact Nat.pow_pos (by omega)
  | f :: r, n => by
    induction n using Nat.strongRecOn with
    | _ n ihn =>
      have ihr := fock_prod_bound_b b hb r n
      have hpf : 1 ≤ b ^ f := Nat.pow_pos (by omega)
      rw [fock_cons]
      simp only [prodDb, prodPb]
      have e1 : fock r n * ((b ^ f - 1) * prodDb b r) = (fock r n * prodDb b r) * (b ^ f - 1) := by
        rw [Nat.mul_comm (b ^ f - 1), Nat.mul_assoc]
      have b1 : (fock r n * prodDb b r) * (b ^ f - 1) ≤ (prodPb b r * b ^ n) * (b ^ f - 1) :=
        Nat.mul_le_mul_right _ ihr
      by_cases hf : 1 ≤ f ∧ f ≤ n
      · simp only [hf, and_self, ite_true]
        have h2 := ihn (n - f) (by omega)
        simp only [prodDb, prodPb] at h2
        have hpow : b ^ f * b ^ (n - f) = b ^ n := by
          rw [← Nat.pow_add]; congr 1; omega
        have e2 : b ^ f * prodPb b r * b ^ (n - f) = prodPb b r * b ^ n := by
          rw [Nat.mul_comm (b ^ f), Nat.mul_assoc, hpow]
        rw [e2] at h2
        have e3 : (prodPb b r * b ^ n) * (b ^ f - 1) + prodPb b r * b ^ n = b ^ f * prodPb b r * b ^ n := by
          have : (b ^ f - 1) + 1 = b ^ f := by omega
          calc (prodPb b r * b ^ n) * (b ^ f - 1) + prodPb b r * b ^ n
              = (prodPb b r * b ^ n) * ((b ^ f - 1) + 1) := by rw [Nat.mul_add, Nat.mul_one]
            _ = b ^ f * prodPb b r * b ^ n := by rw [this]; grind
        rw [Nat.add_mul, e1]; omega
      · simp only [hf, ite_false, Nat.add_zero]
        rw [e1]
        calc (fock r n * prodDb b r) * (b ^ f - 1) ≤ (prodPb b r * b ^ n) * (b ^ f - 1) := b1
          _ ≤ (prodPb b r * b ^ n) * b ^ f := Nat.mul_le_mul_left _ (by omega)
          _ = b ^ f * prodPb b r * b ^ n := by grind

theorem sq_two_pow_le_three_pow : ∀ j, (13 + j) * (13 + j) * 2 ^ (13 + j) ≤ 3 ^ (13 + j)
  | 0 => by decide
  | j + 1 => by
    have ih := sq_two_pow_le_three_pow j
    have e : 13 + (j + 1) = (13 + j) + 1 := by omega
    rw [e, Nat.pow_succ, Nat.pow_succ]
    have h1 : (13 + j + 1) * (13 + j + 1) * 2 ≤ 3 * ((13 + j) * (13 + j)) := by grind
    calc (13 + j + 1) * (13 + j + 1) * (2 ^ (13 + j) * 2)
        = ((13 + j + 1) * (13 + j + 1) * 2) * 2 ^ (13 + j) := by grind
      _ ≤ (3 * ((13 + j) * (13 + j))) * 2 ^ (13 + j) := Nat.mul_le_mul_right _ h1
      _ = 3 * ((13 + j) * (13 + j) * 2 ^ (13 + j)) := by grind
      _ ≤ 3 * 3 ^ (13 + j) := Nat.mul_le_mul_left _ ih
      _ = 3 ^ (13 + j) * 3 := Nat.mul_comm _ _

theorem term_le (b n k : Nat) (hb : 3 ≤ b) (hk : 13 ≤ k) (hkn : k ≤ n) :
    2 ^ k * (k * k * b ^ (n - k)) ≤ b ^ n := by
  obtain ⟨j, rfl⟩ : ∃ j, k = 13 + j := ⟨k - 13, by omega⟩
  have h1 := sq_two_pow_le_three_pow j
  have h2 : 3 ^ (13 + j) ≤ b ^ (13 + j) := Nat.pow_le_pow_left hb _
  have h3 : b ^ (13 + j) * b ^ (n - (13 + j)) = b ^ n := by rw [← Nat.pow_add]; congr 1; omega
  calc 2 ^ (13 + j) * ((13 + j) * (13 + j) * b ^ (n - (13 + j)))
      = ((13 + j) * (13 + j) * 2 ^ (13 + j)) * b ^ (n - (13 + j)) := by grind
    _ ≤ b ^ (13 + j) * b ^ (n - (13 + j)) := Nat.mul_le_mul_right _ (Nat.le_trans h1 h2)
    _ = b ^ n := h3

/-- `Sb b K n m = Σ_{k=K+1}^{m} k² b^{n-k}` -/
def Sb (b K n : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => (if K < m + 1 then (m + 1) * (m + 1) * b ^ (n - (m + 1)) else 0) + Sb b K n m

theorem Sb_small (b K n : Nat) : ∀ m, m ≤ K → Sb b K n m = 0
  | 0, _ => rfl
  | m + 1, h => by
    simp only [Sb]; have : ¬ K < m + 1 := by omega
    simp only [this, ite_false, Nat.zero_add]; exact Sb_small b K n m (by omega)

theorem Sb_mono (b K n a : Nat) : ∀ m, a ≤ m → Sb b K n a ≤ Sb b K n m
  | 0, h => by
    have : a = 0 := by omega
    subst this; exact Nat.le_refl _
  | m + 1, h => by
    by_cases ha : a = m + 1
    · subst ha; exact Nat.le_refl _
    · have := Sb_mono b K n a m (by omega); simp only [Sb]; omega

theorem Sb_geom (b K n : Nat) (hb : 3 ≤ b) (hK : 13 ≤ K) :
    ∀ j, K + j ≤ n → 2 ^ (K + j) * Sb b K n (K + j) + b ^ n ≤ b ^ n * 2 ^ j
  | 0, _ => by rw [Sb_small b K n _ (by omega)]; simp
  | j + 1, h => by
    have ih := Sb_geom b K n hb hK j (by omega)
    have e : K + (j + 1) = (K + j) + 1 := by omega
    rw [e]
    have hs : Sb b K n (K + j + 1) = (K + j + 1) * (K + j + 1) * b ^ (n - (K + j + 1)) + Sb b K n (K + j) := by
      simp only [Sb]; have : K < K + j + 1 := by omega
      simp [this]
    rw [hs, Nat.pow_succ, Nat.pow_succ]
    have ht := term_le b n (K + j + 1) hb (by omega) (by omega)
    rw [Nat.pow_succ] at ht
    have : 2 ^ (K + j) * 2 * ((K + j + 1) * (K + j + 1) * b ^ (n - (K + j + 1)) + Sb b K n (K + j))
        = 2 ^ (K + j) * 2 * ((K + j + 1) * (K + j + 1) * b ^ (n - (K + j + 1)))
          + 2 * (2 ^ (K + j) * Sb b K n (K + j)) := by grind
    rw [this]
    have : b ^ n * (2 ^ j * 2) = 2 * (b ^ n * 2 ^ j) := by grind
    rw [this]; omega

theorem Sb_bound (b K n : Nat) (hb : 3 ≤ b) (hK : 13 ≤ K) :
    ∀ m, m ≤ n → 2 ^ K * Sb b K n m ≤ b ^ n := by
  intro m hm
  by_cases hmK : m ≤ K
  · rw [Sb_small b K n m hmK, Nat.mul_zero]; exact Nat.zero_le _
  · obtain ⟨j, rfl⟩ : ∃ j, m = K + j := ⟨m - K, by omega⟩
    have h := Sb_geom b K n hb hK j hm
    rw [Nat.pow_add] at h
    have hj : 0 < 2 ^ j := Nat.pow_pos (by omega)
    have : (2 ^ K * Sb b K n (K + j)) * 2 ^ j ≤ b ^ n * 2 ^ j := by
      have : 2 ^ K * 2 ^ j * Sb b K n (K + j) = (2 ^ K * Sb b K n (K + j)) * 2 ^ j := by grind
      omega
    exact Nat.le_of_mul_le_mul_right this hj

theorem gsum_hiD (b D K n : Nat) : ∀ N, gsum (fun m => b ^ m) n (hiD D K N) ≤ D * Sb b K n (min N n)
  | 0 => by simp [hiD, gsum, Sb]
  | N + 1 => by
    have ih := gsum_hiD b D K n N
    unfold hiD
    by_cases hK : K < N + 1
    · simp only [hK, ite_true]
      rw [gsum_append, gsum_replicate]
      by_cases hk : N + 1 ≤ n
      · have e1 : min (N + 1) n = N + 1 := by omega
        have e2 : min N n = N := by omega
        rw [e1]; rw [e2] at ih
        have : 1 ≤ N + 1 ∧ N + 1 ≤ n := ⟨by omega, hk⟩
        simp only [this, and_self, ite_true, Sb, hK]
        calc D * ((N + 1) * (N + 1)) * b ^ (n - (N + 1)) + gsum (fun m => b ^ m) n (hiD D K N)
            = D * ((N + 1) * (N + 1) * b ^ (n - (N + 1))) + gsum (fun m => b ^ m) n (hiD D K N) := by
              rw [Nat.mul_assoc]
          _ ≤ D * ((N + 1) * (N + 1) * b ^ (n - (N + 1))) + D * Sb b K n N := Nat.add_le_add_left ih _
          _ = D * ((N + 1) * (N + 1) * b ^ (n - (N + 1)) + Sb b K n N) := (Nat.mul_add _ _ _).symm
      · have e1 : min (N + 1) n = n := by omega
        have e2 : min N n = n := by omega
        rw [e1]; rw [e2] at ih
        have : ¬ (1 ≤ N + 1 ∧ N + 1 ≤ n) := by omega
        simp only [this, ite_false, Nat.mul_zero, Nat.zero_add]; exact ih
    · simp only [hK, ite_false, gsum]; exact Nat.zero_le _

/-- Generic sharp bound from certificates (all side conditions are closed decidable facts). -/
theorem sharp_generic (D b K R cnum cden e T n0 : Nat)
    (hb : 3 ≤ b) (hK : 13 ≤ K) (hR : 2 ≤ R) (hRD : R * D ≤ 2 ^ K)
    (hc : cden * prodPb b (modesD D K) ≤ cnum * prodDb b (modesD D K))
    (hpos : 0 < prodDb b (modesD D K))
    (hbig : (cnum * R * b ^ n0) ^ e ≤ (cden * (R - 1)) ^ e * T ^ n0)
    (hbe : b ^ e ≤ T) (hcd : 0 < cden * (R - 1))
    (hsmall : ∀ n, n < n0 → fock (modesD D n0) n ^ e ≤ T ^ n) :
    ∀ N n, fock (modesD D N) n ^ e ≤ T ^ n := by
  -- uniform exponential bound
  have unif : ∀ N, K ≤ N → ∀ n, cden * (R - 1) * fock (modesD D N) n ≤ cnum * R * b ^ n := by
    intro N hN
    rw [modesD_split D K N hN]
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      have h1 := fock_le_step_high (hiD D K N) (modesD D K) n
      have hlow : cden * fock (modesD D K) n ≤ cnum * b ^ n := by
        have h := fock_prod_bound_b b (by omega) (modesD D K) n
        have : (cden * fock (modesD D K) n) * prodDb b (modesD D K) ≤ (cnum * b ^ n) * prodDb b (modesD D K) := by
          calc (cden * fock (modesD D K) n) * prodDb b (modesD D K)
              = cden * (fock (modesD D K) n * prodDb b (modesD D K)) := by rw [Nat.mul_assoc]
            _ ≤ cden * (prodPb b (modesD D K) * b ^ n) := Nat.mul_le_mul_left _ h
            _ = (cden * prodPb b (modesD D K)) * b ^ n := by rw [Nat.mul_assoc]
            _ ≤ (cnum * prodDb b (modesD D K)) * b ^ n := Nat.mul_le_mul_right _ hc
            _ = (cnum * b ^ n) * prodDb b (modesD D K) := by grind
        exact Nat.le_of_mul_le_mul_right this hpos
      have hg : ∀ L : List Nat, cden * (R - 1) * gsum (fock (hiD D K N ++ modesD D K)) n L
          ≤ cnum * R * gsum (fun m => b ^ m) n L := by
        intro L; induction L with
        | nil => simp [gsum]
        | cons g r ihL =>
          simp only [gsum]; rw [Nat.mul_add, Nat.mul_add]
          apply Nat.add_le_add _ ihL
          by_cases hg : 1 ≤ g ∧ g ≤ n
          · simp only [hg, and_self, ite_true]; exact ih (n - g) (by omega)
          · simp [hg]
      have htail : R * gsum (fun m => b ^ m) n (hiD D K N) ≤ b ^ n := by
        have a1 := gsum_hiD b D K n N
        have a2 := Sb_mono b K n (min N n) n (Nat.min_le_right N n)
        have a3 := Sb_bound b K n hb hK n (Nat.le_refl n)
        calc R * gsum (fun m => b ^ m) n (hiD D K N) ≤ R * (D * Sb b K n (min N n)) := Nat.mul_le_mul_left _ a1
          _ ≤ R * (D * Sb b K n n) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ a2)
          _ = (R * D) * Sb b K n n := by rw [Nat.mul_assoc]
          _ ≤ 2 ^ K * Sb b K n n := Nat.mul_le_mul_right _ hRD
          _ ≤ b ^ n := a3
      have hgL := hg (hiD D K N)
      have m1 : cden * (R - 1) * fock (hiD D K N ++ modesD D K) n
          ≤ cden * (R - 1) * fock (modesD D K) n + cden * (R - 1) * gsum (fock (hiD D K N ++ modesD D K)) n (hiD D K N) := by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ h1
      have m2 : cden * (R - 1) * fock (modesD D K) n ≤ (R - 1) * (cnum * b ^ n) := by
        calc cden * (R - 1) * fock (modesD D K) n = (R - 1) * (cden * fock (modesD D K) n) := by grind
          _ ≤ (R - 1) * (cnum * b ^ n) := Nat.mul_le_mul_left _ hlow
      have m3 : cnum * R * gsum (fun m => b ^ m) n (hiD D K N) ≤ cnum * b ^ n := by
        calc cnum * R * gsum (fun m => b ^ m) n (hiD D K N) = cnum * (R * gsum (fun m => b ^ m) n (hiD D K N)) := by rw [Nat.mul_assoc]
          _ ≤ cnum * b ^ n := Nat.mul_le_mul_left _ htail
      have m4 : (R - 1) * (cnum * b ^ n) + cnum * b ^ n = cnum * R * b ^ n := by
        have : R = (R - 1) + 1 := by omega
        conv => rhs; rw [this]
        grind
      omega
  -- large n
  have big : ∀ j, (cnum * R * b ^ (n0 + j)) ^ e ≤ (cden * (R - 1)) ^ e * T ^ (n0 + j) := by
    intro j; induction j with
    | zero => simpa using hbig
    | succ j ih =>
      have e1 : n0 + (j + 1) = (n0 + j) + 1 := by omega
      rw [e1, Nat.pow_succ, Nat.pow_succ]
      calc (cnum * R * (b ^ (n0 + j) * b)) ^ e = (cnum * R * b ^ (n0 + j)) ^ e * b ^ e := by
            rw [← Nat.mul_assoc, Nat.mul_pow]
        _ ≤ ((cden * (R - 1)) ^ e * T ^ (n0 + j)) * T := Nat.mul_le_mul ih hbe
        _ = (cden * (R - 1)) ^ e * (T ^ (n0 + j) * T) := by rw [Nat.mul_assoc]
  intro N n
  by_cases hn : n < n0
  · by_cases hN : n0 ≤ N
    · have : fock (modesD D N) n = fock (modesD D n0) n := by
        rw [modesD_split D n0 N hN]
        exact fock_append_big _ _ _ (fun g hg => by have := hiD_gt D n0 N g hg; omega)
      rw [this]; exact hsmall n hn
    · have h1 : fock (modesD D N) n ≤ fock (modesD D n0) n := by
        rw [modesD_split D N n0 (by omega)]; exact fock_le_append _ _ _
      exact Nat.le_trans (Nat.pow_le_pow_left h1 e) (hsmall n hn)
  · obtain ⟨j, rfl⟩ : ∃ j, n = n0 + j := ⟨n - n0, by omega⟩
    have hF : fock (modesD D N) (n0 + j) ≤ fock (modesD D (max N K)) (n0 + j) := by
      rw [modesD_split D N (max N K) (by omega)]; exact fock_le_append _ _ _
    have h1 := unif (max N K) (by omega) (n0 + j)
    have h2 : (cden * (R - 1) * fock (modesD D N) (n0 + j)) ^ e ≤ (cnum * R * b ^ (n0 + j)) ^ e :=
      Nat.pow_le_pow_left (Nat.le_trans (Nat.mul_le_mul_left _ hF) h1) e
    rw [Nat.mul_pow] at h2
    have h3 := Nat.le_trans h2 (big j)
    exact Nat.le_of_mul_le_mul_left h3 (Nat.pow_pos hcd)


/-! ### instances: the optimal constant κ(D) for D = 1, …, 9 -/

theorem le_foldr_max : ∀ (L : List Nat), ∀ g ∈ L, g ≤ L.foldr max 0
  | [], g, h => by simp at h
  | a :: L, g, h => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 h with h | h
    · subst h; exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_foldr_max L g h) (Nat.le_max_right _ _)

theorem fock_eq_row (L : List Nat) (m n : Nat) (hn : n < m) :
    fock L n = (compRow L m).getD (m - 1 - n) 0 := by
  rw [compRow_correct, rp_getD _ m (m - 1 - n) (by omega)]; congr 1; omega

/-- class D = 1 (conformal scalar): κ(1) = ln 61 / 4 -/
theorem kappa_1 (L : List Nat) (hpos : ∀ g ∈ L, 1 ≤ g) (hdeg : ∀ k, cnt k L ≤ 1 * (k * k)) (n : Nat) :
    fock L n ^ 4 ≤ 61 ^ n := by
  have h := class_dominated 1 _ L hpos (le_foldr_max L) hdeg n
  rw [← modes_eq_modesD1] at h
  exact Nat.le_trans (Nat.pow_le_pow_left h 4) (fock_sharp _ n)

set_option maxRecDepth 100000 in
theorem small_2 : ∀ n, n < 15 → ((compRow (modesD 2 15) 15).getD (15 - 1 - n) 0) ^ 2 ≤ 14 ^ n := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem witness_2 : (compRow (modesD 2 2) 3).getD 0 0 = 14 := by decide +kernel

set_option maxRecDepth 100000 in
theorem cert_2 : 1000 * prodPb 3 (modesD 2 13) ≤ 24857 * prodDb 3 (modesD 2 13) ∧
    0 < prodDb 3 (modesD 2 13) ∧
    (24857 * 4096 * 3 ^ 15) ^ 2 ≤ (1000 * (4096 - 1)) ^ 2 * 14 ^ 15 := by decide +kernel

/-- class D = 2: every field with at most 2·k² modes at frequency k satisfies F(n)^2 ≤ 14^n,
and the extremal list attains F(2) = 14; hence κ(2) = ln 14 / 2. -/
theorem kappa_2 : (∀ (L : List Nat), (∀ g ∈ L, 1 ≤ g) → (∀ k, cnt k L ≤ 2 * (k * k)) →
      ∀ n, fock L n ^ 2 ≤ 14 ^ n) ∧ fock (modesD 2 2) 2 = 14 := by
  obtain ⟨c1, c2, c3⟩ := cert_2
  have hall := sharp_generic 2 3 13 4096 24857 1000 2 14 15 (by decide) (by decide) (by decide)
    (by decide) c1 c2 c3 (by decide) (by decide)
    (fun n hn => by rw [fock_eq_row _ 15 n hn]; exact small_2 n hn)
  refine ⟨fun L hpos hdeg n => ?_, ?_⟩
  · have h := class_dominated 2 _ L hpos (le_foldr_max L) hdeg n
    exact Nat.le_trans (Nat.pow_le_pow_left h 2) (hall _ n)
  · rw [fock_eq_row _ 3 2 (by decide)]; exact witness_2

set_option maxRecDepth 100000 in
theorem small_3 : ∀ n, n < 11 → ((compRow (modesD 3 11) 11).getD (11 - 1 - n) 0) ^ 2 ≤ 22 ^ n := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem witness_3 : (compRow (modesD 3 2) 3).getD 0 0 = 22 := by decide +kernel

set_option maxRecDepth 100000 in
theorem cert_3 : 1000 * prodPb 3 (modesD 3 13) ≤ 123928 * prodDb 3 (modesD 3 13) ∧
    0 < prodDb 3 (modesD 3 13) ∧
    (123928 * 2730 * 3 ^ 11) ^ 2 ≤ (1000 * (2730 - 1)) ^ 2 * 22 ^ 11 := by decide +kernel

/-- class D = 3: every field with at most 3·k² modes at frequency k satisfies F(n)^2 ≤ 22^n,
and the extremal list attains F(2) = 22; hence κ(3) = ln 22 / 2. -/
theorem kappa_3 : (∀ (L : List Nat), (∀ g ∈ L, 1 ≤ g) → (∀ k, cnt k L ≤ 3 * (k * k)) →
      ∀ n, fock L n ^ 2 ≤ 22 ^ n) ∧ fock (modesD 3 2) 2 = 22 := by
  obtain ⟨c1, c2, c3⟩ := cert_3
  have hall := sharp_generic 3 3 13 2730 123928 1000 2 22 11 (by decide) (by decide) (by decide)
    (by decide) c1 c2 c3 (by decide) (by decide)
    (fun n hn => by rw [fock_eq_row _ 11 n hn]; exact small_3 n hn)
  refine ⟨fun L hpos hdeg n => ?_, ?_⟩
  · have h := class_dominated 3 _ L hpos (le_foldr_max L) hdeg n
    exact Nat.le_trans (Nat.pow_le_pow_left h 2) (hall _ n)
  · rw [fock_eq_row _ 3 2 (by decide)]; exact witness_3

set_option maxRecDepth 100000 in
theorem small_4 : ∀ n, n < 11 → ((compRow (modesD 4 11) 11).getD (11 - 1 - n) 0) ^ 2 ≤ 31 ^ n := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem witness_4 : (compRow (modesD 4 2) 3).getD 0 0 = 31 := by decide +kernel

set_option maxRecDepth 100000 in
theorem cert_4 : 1000 * prodPb 3 (modesD 4 13) ≤ 617858 * prodDb 3 (modesD 4 13) ∧
    0 < prodDb 3 (modesD 4 13) ∧
    (617858 * 2048 * 3 ^ 11) ^ 2 ≤ (1000 * (2048 - 1)) ^ 2 * 31 ^ 11 := by decide +kernel

/-- class D = 4: every field with at most 4·k² modes at frequency k satisfies F(n)^2 ≤ 31^n,
and the extremal list attains F(2) = 31; hence κ(4) = ln 31 / 2. -/
theorem kappa_4 : (∀ (L : List Nat), (∀ g ∈ L, 1 ≤ g) → (∀ k, cnt k L ≤ 4 * (k * k)) →
      ∀ n, fock L n ^ 2 ≤ 31 ^ n) ∧ fock (modesD 4 2) 2 = 31 := by
  obtain ⟨c1, c2, c3⟩ := cert_4
  have hall := sharp_generic 4 3 13 2048 617858 1000 2 31 11 (by decide) (by decide) (by decide)
    (by decide) c1 c2 c3 (by decide) (by decide)
    (fun n hn => by rw [fock_eq_row _ 11 n hn]; exact small_4 n hn)
  refine ⟨fun L hpos hdeg n => ?_, ?_⟩
  · have h := class_dominated 4 _ L hpos (le_foldr_max L) hdeg n
    exact Nat.le_trans (Nat.pow_le_pow_left h 2) (hall _ n)
  · rw [fock_eq_row _ 3 2 (by decide)]; exact witness_4

set_option maxRecDepth 100000 in
theorem small_5 : ∀ n, n < 11 → ((compRow (modesD 5 11) 11).getD (11 - 1 - n) 0) ^ 2 ≤ 41 ^ n := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem witness_5 : (compRow (modesD 5 2) 3).getD 0 0 = 41 := by decide +kernel

set_option maxRecDepth 100000 in
theorem cert_5 : 1000 * prodPb 3 (modesD 5 13) ≤ 3080425 * prodDb 3 (modesD 5 13) ∧
    0 < prodDb 3 (modesD 5 13) ∧
    (3080425 * 1638 * 3 ^ 11) ^ 2 ≤ (1000 * (1638 - 1)) ^ 2 * 41 ^ 11 := by decide +kernel

/-- class D = 5: every field with at most 5·k² modes at frequency k satisfies F(n)^2 ≤ 41^n,
and the extremal list attains F(2) = 41; hence κ(5) = ln 41 / 2. -/
theorem kappa_5 : (∀ (L : List Nat), (∀ g ∈ L, 1 ≤ g) → (∀ k, cnt k L ≤ 5 * (k * k)) →
      ∀ n, fock L n ^ 2 ≤ 41 ^ n) ∧ fock (modesD 5 2) 2 = 41 := by
  obtain ⟨c1, c2, c3⟩ := cert_5
  have hall := sharp_generic 5 3 13 1638 3080425 1000 2 41 11 (by decide) (by decide) (by decide)
    (by decide) c1 c2 c3 (by decide) (by decide)
    (fun n hn => by rw [fock_eq_row _ 11 n hn]; exact small_5 n hn)
  refine ⟨fun L hpos hdeg n => ?_, ?_⟩
  · have h := class_dominated 5 _ L hpos (le_foldr_max L) hdeg n
    exact Nat.le_trans (Nat.pow_le_pow_left h 2) (hall _ n)
  · rw [fock_eq_row _ 3 2 (by decide)]; exact witness_5

set_option maxRecDepth 100000 in
theorem small_6 : ∀ n, n < 11 → ((compRow (modesD 6 11) 11).getD (11 - 1 - n) 0) ^ 2 ≤ 52 ^ n := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem witness_6 : (compRow (modesD 6 2) 3).getD 0 0 = 52 := by decide +kernel

set_option maxRecDepth 100000 in
theorem cert_6 : 1000 * prodPb 3 (modesD 6 13) ≤ 15357930 * prodDb 3 (modesD 6 13) ∧
    0 < prodDb 3 (modesD 6 13) ∧
    (15357930 * 1365 * 3 ^ 11) ^ 2 ≤ (1000 * (1365 - 1)) ^ 2 * 52 ^ 11 := by decide +kernel

/-- class D = 6: every field with at most 6·k² modes at frequency k satisfies F(n)^2 ≤ 52^n,
and the extremal list attains F(2) = 52; hence κ(6) = ln 52 / 2. -/
theorem kappa_6 : (∀ (L : List Nat), (∀ g ∈ L, 1 ≤ g) → (∀ k, cnt k L ≤ 6 * (k * k)) →
      ∀ n, fock L n ^ 2 ≤ 52 ^ n) ∧ fock (modesD 6 2) 2 = 52 := by
  obtain ⟨c1, c2, c3⟩ := cert_6
  have hall := sharp_generic 6 3 13 1365 15357930 1000 2 52 11 (by decide) (by decide) (by decide)
    (by decide) c1 c2 c3 (by decide) (by decide)
    (fun n hn => by rw [fock_eq_row _ 11 n hn]; exact small_6 n hn)
  refine ⟨fun L hpos hdeg n => ?_, ?_⟩
  · have h := class_dominated 6 _ L hpos (le_foldr_max L) hdeg n
    exact Nat.le_trans (Nat.pow_le_pow_left h 2) (hall _ n)
  · rw [fock_eq_row _ 3 2 (by decide)]; exact witness_6

set_option maxRecDepth 100000 in
theorem small_7 : ∀ n, n < 12 → ((compRow (modesD 7 12) 12).getD (12 - 1 - n) 0) ^ 1 ≤ 8 ^ n := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem witness_7 : (compRow (modesD 7 1) 2).getD 0 0 = 8 := by decide +kernel

set_option maxRecDepth 100000 in
theorem cert_7 : 1000 * prodPb 3 (modesD 7 13) ≤ 76569320 * prodDb 3 (modesD 7 13) ∧
    0 < prodDb 3 (modesD 7 13) ∧
    (76569320 * 1170 * 3 ^ 12) ^ 1 ≤ (1000 * (1170 - 1)) ^ 1 * 8 ^ 12 := by decide +kernel

/-- class D = 7: every field with at most 7·k² modes at frequency k satisfies F(n)^1 ≤ 8^n,
and the extremal list attains F(1) = 8; hence κ(7) = ln 8 / 1. -/
theorem kappa_7 : (∀ (L : List Nat), (∀ g ∈ L, 1 ≤ g) → (∀ k, cnt k L ≤ 7 * (k * k)) →
      ∀ n, fock L n ^ 1 ≤ 8 ^ n) ∧ fock (modesD 7 1) 1 = 8 := by
  obtain ⟨c1, c2, c3⟩ := cert_7
  have hall := sharp_generic 7 3 13 1170 76569320 1000 1 8 12 (by decide) (by decide) (by decide)
    (by decide) c1 c2 c3 (by decide) (by decide)
    (fun n hn => by rw [fock_eq_row _ 12 n hn]; exact small_7 n hn)
  refine ⟨fun L hpos hdeg n => ?_, ?_⟩
  · have h := class_dominated 7 _ L hpos (le_foldr_max L) hdeg n
    exact Nat.le_trans (Nat.pow_le_pow_left h 1) (hall _ n)
  · rw [fock_eq_row _ 2 1 (by decide)]; exact witness_7

set_option maxRecDepth 100000 in
theorem small_8 : ∀ n, n < 12 → ((compRow (modesD 8 12) 12).getD (12 - 1 - n) 0) ^ 1 ≤ 9 ^ n := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem witness_8 : (compRow (modesD 8 1) 2).getD 0 0 = 9 := by decide +kernel

set_option maxRecDepth 100000 in
theorem cert_8 : 1000 * prodPb 3 (modesD 8 13) ≤ 381748116 * prodDb 3 (modesD 8 13) ∧
    0 < prodDb 3 (modesD 8 13) ∧
    (381748116 * 1024 * 3 ^ 12) ^ 1 ≤ (1000 * (1024 - 1)) ^ 1 * 9 ^ 12 := by decide +kernel

/-- class D = 8: every field with at most 8·k² modes at frequency k satisfies F(n)^1 ≤ 9^n,
and the extremal list attains F(1) = 9; hence κ(8) = ln 9 / 1. -/
theorem kappa_8 : (∀ (L : List Nat), (∀ g ∈ L, 1 ≤ g) → (∀ k, cnt k L ≤ 8 * (k * k)) →
      ∀ n, fock L n ^ 1 ≤ 9 ^ n) ∧ fock (modesD 8 1) 1 = 9 := by
  obtain ⟨c1, c2, c3⟩ := cert_8
  have hall := sharp_generic 8 3 13 1024 381748116 1000 1 9 12 (by decide) (by decide) (by decide)
    (by decide) c1 c2 c3 (by decide) (by decide)
    (fun n hn => by rw [fock_eq_row _ 12 n hn]; exact small_8 n hn)
  refine ⟨fun L hpos hdeg n => ?_, ?_⟩
  · have h := class_dominated 8 _ L hpos (le_foldr_max L) hdeg n
    exact Nat.le_trans (Nat.pow_le_pow_left h 1) (hall _ n)
  · rw [fock_eq_row _ 2 1 (by decide)]; exact witness_8

set_option maxRecDepth 100000 in
theorem small_9 : ∀ n, n < 13 → ((compRow (modesD 9 13) 13).getD (13 - 1 - n) 0) ^ 1 ≤ 10 ^ n := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem witness_9 : (compRow (modesD 9 1) 2).getD 0 0 = 10 := by decide +kernel

set_option maxRecDepth 100000 in
theorem cert_9 : 1000 * prodPb 3 (modesD 9 13) ≤ 1903263918 * prodDb 3 (modesD 9 13) ∧
    0 < prodDb 3 (modesD 9 13) ∧
    (1903263918 * 910 * 3 ^ 13) ^ 1 ≤ (1000 * (910 - 1)) ^ 1 * 10 ^ 13 := by decide +kernel

/-- class D = 9: every field with at most 9·k² modes at frequency k satisfies F(n)^1 ≤ 10^n,
and the extremal list attains F(1) = 10; hence κ(9) = ln 10 / 1. -/
theorem kappa_9 : (∀ (L : List Nat), (∀ g ∈ L, 1 ≤ g) → (∀ k, cnt k L ≤ 9 * (k * k)) →
      ∀ n, fock L n ^ 1 ≤ 10 ^ n) ∧ fock (modesD 9 1) 1 = 10 := by
  obtain ⟨c1, c2, c3⟩ := cert_9
  have hall := sharp_generic 9 3 13 910 1903263918 1000 1 10 13 (by decide) (by decide) (by decide)
    (by decide) c1 c2 c3 (by decide) (by decide)
    (fun n hn => by rw [fock_eq_row _ 13 n hn]; exact small_9 n hn)
  refine ⟨fun L hpos hdeg n => ?_, ?_⟩
  · have h := class_dominated 9 _ L hpos (le_foldr_max L) hdeg n
    exact Nat.le_trans (Nat.pow_le_pow_left h 1) (hall _ n)
  · rw [fock_eq_row _ 2 1 (by decide)]; exact witness_9


/-! ## Part VIII. End-to-end field theorems and spectral bookkeeping -/

/-- **End-to-end theorem, conformal scalar on S³_R.**  With the spectrum list `modes N`
(frequency k·c/R with multiplicity k², k ≤ N): the explicit enumeration `vecs` lists every
occupation vector of energy ≤ n·ħc/R exactly once, their number F satisfies F⁴ ≤ 61ⁿ, and
F = 61 at n = 4 (N ≥ 4).  Hence sup_n ln F(n)/n = ln 61 / 4 exactly. -/
theorem conformal_scalar_end_to_end (N n : Nat) :
    (vecs (modes N) n).Nodup ∧
    (∀ v, v ∈ vecs (modes N) n ↔ v.length = (modes N).length ∧ energy (modes N) v ≤ n) ∧
    (vecs (modes N) n).length ^ 4 ≤ 61 ^ n ∧
    (4 ≤ N → (vecs (modes N) 4).length = 61) := by
  have hpos : ∀ g ∈ modes N, 1 ≤ g := by rw [modes_eq_modesD1]; exact modesD_pos 1 N
  refine ⟨nodup_vecs _ _, mem_vecs _ hpos n, ?_, fun h => ?_⟩
  · rw [length_vecs _ hpos]; exact fock_sharp N n
  · rw [length_vecs _ hpos]; exact fock_four N h

/-! ### Maxwell field on S³_R: frequencies k c/R (k ≥ 2), degeneracy 2(k² − 1) -/

def maxwellModes : Nat → List Nat
  | 0 => []
  | N + 1 => List.replicate (2 * ((N + 1) * (N + 1) - 1)) (N + 1) ++ maxwellModes N

theorem cnt_maxwell (k : Nat) : ∀ N, cnt k (maxwellModes N) ≤ 2 * (k * k)
  | 0 => by simp [maxwellModes, cnt]
  | N + 1 => by
    simp only [maxwellModes, cnt_append, cnt_replicate]
    have ih := cnt_maxwell k N
    by_cases h : N + 1 = k
    · subst h
      have : cnt (N + 1) (maxwellModes N) = 0 := by
        have hg : ∀ M, M ≤ N → cnt (N + 1) (maxwellModes M) = 0 := by
          intro M hM; induction M with
          | zero => rfl
          | succ M ihM =>
            simp only [maxwellModes, cnt_append, cnt_replicate]
            have : M + 1 ≠ N + 1 := by omega
            simp [this, ihM (by omega)]
            try omega
        exact hg N (Nat.le_refl N)
      simp [this]; omega
    · simp [h]; omega

theorem maxwell_pos : ∀ N, ∀ g ∈ maxwellModes N, 1 ≤ g
  | 0 => by simp [maxwellModes]
  | N + 1 => by
    intro g hg; simp only [maxwellModes, List.mem_append] at hg
    rcases hg with hg | hg
    · rw [List.eq_of_mem_replicate hg]; omega
    · exact maxwell_pos N g hg

/-- Maxwell field: F(n)² ≤ 14ⁿ for every cut-off (class D = 2). -/
theorem maxwell_bound (N n : Nat) : (vecs (maxwellModes N) n).length ^ 2 ≤ 14 ^ n := by
  rw [length_vecs _ (maxwell_pos N)]
  exact kappa_2.1 _ (maxwell_pos N) (cnt_maxwell · N) n

/-! ### Fermions: Pauli exclusion only lowers the count -/

/-- occupation numbers 0 or 1 -/
def fockF : List Nat → Nat → Nat
  | [], _ => 1
  | f :: r, n => fockF r n + if 1 ≤ f ∧ f ≤ n then fockF r (n - f) else 0

theorem fockF_le_fock : ∀ (L : List Nat) (n : Nat), fockF L n ≤ fock L n
  | [], n => by simp [fockF, fock]
  | f :: r, n => by
    simp only [fockF]; rw [fock_cons]
    have h1 := fockF_le_fock r n
    by_cases hf : 1 ≤ f ∧ f ≤ n
    · simp only [hf, and_self, ite_true]
      have h2 := fockF_le_fock r (n - f)
      have h3 := fock_le_cons f r (n - f)
      omega
    · simp only [hf, ite_false, Nat.add_zero]; exact h1

/-- Dirac field on S³_R, units ħc/(2R): frequency m = 2k+3 with 4(k+1)(k+2) = m² − 1
single-particle states (particles and antiparticles). -/
def diracModes : Nat → List Nat
  | 0 => []
  | K + 1 => List.replicate (4 * ((K + 1) * (K + 2))) (2 * K + 3) ++ diracModes K

theorem dirac_identity (k : Nat) : 4 * ((k + 1) * (k + 2)) + 1 = (2 * k + 3) * (2 * k + 3) := by grind

theorem cnt_dirac (m : Nat) : ∀ K, cnt m (diracModes K) ≤ 1 * (m * m)
  | 0 => by simp [diracModes, cnt]
  | K + 1 => by
    simp only [diracModes, cnt_append, cnt_replicate]
    by_cases h : 2 * K + 3 = m
    · subst h
      have : cnt (2 * K + 3) (diracModes K) = 0 := by
        have hg : ∀ M, M ≤ K → cnt (2 * K + 3) (diracModes M) = 0 := by
          intro M hM; induction M with
          | zero => rfl
          | succ M ihM =>
            simp only [diracModes, cnt_append, cnt_replicate]
            have : 2 * M + 3 ≠ 2 * K + 3 := by omega
            simp [this, ihM (by omega)]
            try omega
        exact hg K (Nat.le_refl K)
      have := dirac_identity K
      simp; omega
    · have := cnt_dirac m K; simp [h]; omega

theorem dirac_pos : ∀ K, ∀ g ∈ diracModes K, 1 ≤ g
  | 0 => by simp [diracModes]
  | K + 1 => by
    intro g hg; simp only [diracModes, List.mem_append] at hg
    rcases hg with hg | hg
    · rw [List.eq_of_mem_replicate hg]; omega
    · exact dirac_pos K g hg

/-- Dirac field: the number of fermionic Fock states with E ≤ n·ħc/(2R) satisfies F⁴ ≤ 61ⁿ
for every cut-off. -/
theorem dirac_bound (K n : Nat) : fockF (diracModes K) n ^ 4 ≤ 61 ^ n :=
  Nat.le_trans (Nat.pow_le_pow_left (fockF_le_fock _ n) 4)
    (kappa_1 _ (dirac_pos K) (cnt_dirac · K) n)

/-! ### arithmetic of the classical multiplicities -/

/-- dim P_k(ℝ⁴) − dim P_{k−2}(ℝ⁴) = (k+1)² (with 6·dim P_k = (k+3)(k+2)(k+1)).  The
linear-algebra statement dim H_k = (k+1)² is `APEX.S3.Sphere.finrank_HH_real` /
`APEX.S3.Density.finrank_harm` in the Mathlib-based APEX package. -/
theorem harmonic_dim_arith (k : Nat) :
    (k + 3) * (k + 2) * (k + 1) = (k + 1) * k * (k - 1) + 6 * ((k + 1) * (k + 1)) := by
  cases k with
  | zero => rfl
  | succ k => simp only [Nat.add_sub_cancel]; grind

/-- Berger splitting: harmonic bidegree-(p,q) dimension (p+1)(q+1) − pq = p+q+1. -/
theorem berger_bidegree_arith (p q : Nat) : (p + 1) * (q + 1) = p * q + (p + q + 1) := by grind

end FockBekenstein
