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

/-! ## Part IX. κ(D) = ln(D+1) for every D ≥ 7 (symbolic D)

The energy identity  n·F(n) = Σ_{m<n} F(m) + Σ_{g∈L} Σ_{j≥1, jg≤n} g·F(n−jg)  holds for every
mode list (it is the cumulative form of n·p(n) = Σ_j s(j) p(n−j), s(j) = Σ_{g∣j} g).
Combined with at most D·k² modes at frequency k it gives F(n) ≤ (D+1)ⁿ by strong induction
for every D ≥ 7; the threshold D = 7 is forced at n = 2. -/

/-- `tw g h n = Σ_{j≥1, j·g ≤ n} g · h (n − j g)` (zero when g = 0). -/
def tw (g : Nat) (h : Nat → Nat) (n : Nat) : Nat :=
  if _hg : 1 ≤ g ∧ g ≤ n then g * h (n - g) + tw g h (n - g) else 0
termination_by n
decreasing_by omega

theorem tw_eq (g : Nat) (h : Nat → Nat) (n : Nat) :
    tw g h n = if 1 ≤ g ∧ g ≤ n then g * h (n - g) + tw g h (n - g) else 0 := by
  rw [tw]; simp

/-- `tsum h n L = Σ_{g ∈ L} tw g h n` -/
def tsum (h : Nat → Nat) (n : Nat) : List Nat → Nat
  | [] => 0
  | g :: r => tw g h n + tsum h n r

theorem tw_add (g : Nat) (A C : Nat → Nat) :
    ∀ n, tw g (fun m => A m + C m) n = tw g A n + tw g C n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [tw_eq, tw_eq g A, tw_eq g C]
    by_cases hc : 1 ≤ g ∧ g ≤ n
    · simp only [hc, and_self, ite_true]; rw [ih (n - g) (by omega), Nat.mul_add]; omega
    · simp only [hc, ite_false]

theorem tw_shift (g f : Nat) (B : Nat → Nat) :
    ∀ n, tw g (fun m => if 1 ≤ f ∧ f ≤ m then B (m - f) else 0) n
      = if 1 ≤ f ∧ f ≤ n then tw g B (n - f) else 0 := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [tw_eq]
    by_cases hc : 1 ≤ g ∧ g ≤ n
    · simp only [hc, and_self, ite_true]
      rw [ih (n - g) (by omega)]
      by_cases hf : 1 ≤ f ∧ f ≤ n - g
      · have hf' : 1 ≤ f ∧ f ≤ n := ⟨hf.1, by omega⟩
        have hg' : 1 ≤ g ∧ g ≤ n - f := ⟨hc.1, by omega⟩
        simp only [hf, hf', and_self, ite_true]
        rw [tw_eq g B (n - f)]; simp only [hg', and_self, ite_true]
        have e1 : n - g - f = n - f - g := by omega
        rw [e1]
      · simp only [hf, ite_false, Nat.mul_zero, Nat.zero_add]
        by_cases hf2 : 1 ≤ f ∧ f ≤ n
        · simp only [hf2, and_self, ite_true]
          have hg' : ¬ (1 ≤ g ∧ g ≤ n - f) := by omega
          rw [tw_eq g B (n - f)]; simp only [hg', ite_false]
        · simp only [hf2, ite_false]
    · simp only [hc, ite_false]
      by_cases hf2 : 1 ≤ f ∧ f ≤ n
      · simp only [hf2, and_self, ite_true]
        have hg' : ¬ (1 ≤ g ∧ g ≤ n - f) := by omega
        rw [tw_eq g B (n - f)]; simp only [hg', ite_false]
      · simp only [hf2, ite_false]

theorem tsum_add (A C : Nat → Nat) (n : Nat) :
    ∀ L, tsum (fun m => A m + C m) n L = tsum A n L + tsum C n L
  | [] => rfl
  | g :: r => by simp only [tsum]; rw [tw_add, tsum_add A C n r]; omega

theorem tsum_shift (f : Nat) (B : Nat → Nat) (n : Nat) :
    ∀ L, tsum (fun m => if 1 ≤ f ∧ f ≤ m then B (m - f) else 0) n L
      = if 1 ≤ f ∧ f ≤ n then tsum B (n - f) L else 0
  | [] => by simp only [tsum]; split <;> rfl
  | g :: r => by
    simp only [tsum]; rw [tw_shift, tsum_shift f B n r]
    split <;> simp

theorem sumTo_shift_if (f : Nat) (B : Nat → Nat) :
    ∀ n, sumTo (fun m => if 1 ≤ f ∧ f ≤ m then B (m - f) else 0) n
      = if 1 ≤ f ∧ f ≤ n then sumTo B (n - f) else 0
  | 0 => by simp only [sumTo]; split <;> first | rfl | omega
  | n + 1 => by
    simp only [sumTo]; rw [sumTo_shift_if f B n]
    by_cases h1 : 1 ≤ f ∧ f ≤ n
    · have h2 : 1 ≤ f ∧ f ≤ n + 1 := ⟨h1.1, by omega⟩
      simp only [h1, h2, and_self, ite_true]
      have : n + 1 - f = (n - f) + 1 := by omega
      rw [this]; rfl
    · simp only [h1, ite_false, Nat.zero_add]
      by_cases h3 : 1 ≤ f ∧ f ≤ n + 1
      · have : n + 1 - f = 0 := by omega
        simp only [h3, and_self, ite_true, this]; rfl
      · simp only [h3, ite_false]

theorem fock_fun (f : Nat) (r : List Nat) :
    fock (f :: r) = fun m => fock r m + if 1 ≤ f ∧ f ≤ m then fock (f :: r) (m - f) else 0 := by
  funext m; exact fock_cons f r m

/-- **Energy identity** (exact, every mode list):
n·F_L(n) = Σ_{m<n} F_L(m) + Σ_{g∈L} Σ_{j≥1, jg≤n} g·F_L(n − jg). -/
theorem fock_energy : ∀ (L : List Nat) (n : Nat),
    n * fock L n = sumTo (fock L) n + tsum (fock L) n L
  | [], n => by
    simp only [tsum, Nat.add_zero]
    have h1 : fock [] = fun _ => 1 := by funext m; simp [fock]
    rw [h1]
    induction n with
    | zero => rfl
    | succ n ih => simp only [sumTo]; rw [← ih]; simp
  | f :: r, n => by
    induction n using Nat.strongRecOn with
    | _ n ih =>
      have IH := fock_energy r n
      have hX := fock_fun f r
      -- unfold the left factor and the two sums on the right
      have eS : sumTo (fock (f :: r)) n
          = sumTo (fock r) n + if 1 ≤ f ∧ f ≤ n then sumTo (fock (f :: r)) (n - f) else 0 := by
        conv => lhs; rw [hX]
        rw [sumTo_add, sumTo_shift_if]
      have eT : tsum (fock (f :: r)) n r
          = tsum (fock r) n r + if 1 ≤ f ∧ f ≤ n then tsum (fock (f :: r)) (n - f) r else 0 := by
        conv => lhs; rw [hX]
        rw [tsum_add, tsum_shift]
      have eW := tw_eq f (fock (f :: r)) n
      have eF := fock_cons f r n
      simp only [tsum]
      rw [eS, eT, eW, eF]
      by_cases hc : 1 ≤ f ∧ f ≤ n
      · simp only [hc, and_self, ite_true]
        have ihn := ih (n - f) (by omega)
        simp only [tsum] at ihn
        have hsplit : n * fock (f :: r) (n - f)
            = (n - f) * fock (f :: r) (n - f) + f * fock (f :: r) (n - f) := by
          rw [← Nat.add_mul]; congr 1; omega
        rw [Nat.mul_add, hsplit, ihn, IH]; omega
      · simp only [hc, ite_false, Nat.add_zero, Nat.zero_add]; exact IH

/-! ### grouping by frequency and the class bound -/

/-- `csum T c m = Σ_{k=1}^{m} c k · T k` -/
def csum (T : Nat → Nat) (c : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => c (m + 1) * T (m + 1) + csum T c m

theorem csum_add (T c c' : Nat → Nat) :
    ∀ m, csum T (fun k => c k + c' k) m = csum T c m + csum T c' m
  | 0 => rfl
  | m + 1 => by simp only [csum]; rw [csum_add T c c' m, Nat.add_mul]; omega

theorem csum_single (T : Nat → Nat) (g : Nat) :
    ∀ m, csum T (fun k => if g = k then 1 else 0) m = if 1 ≤ g ∧ g ≤ m then T g else 0
  | 0 => by simp [csum]; omega
  | m + 1 => by
    simp only [csum]; rw [csum_single T g m]
    by_cases hg : g = m + 1
    · subst hg; simp; intro hh; omega
    · simp only [hg, ite_false, Nat.zero_mul, Nat.zero_add]
      by_cases h1 : 1 ≤ g ∧ g ≤ m
      · have : 1 ≤ g ∧ g ≤ m + 1 := ⟨h1.1, by omega⟩
        simp [h1, this]
      · have : ¬ (1 ≤ g ∧ g ≤ m + 1) := by omega
        simp [h1, this]

theorem csum_mono (T : Nat → Nat) {c c' : Nat → Nat} (H : ∀ k, c k ≤ c' k) :
    ∀ m, csum T c m ≤ csum T c' m
  | 0 => Nat.le_refl _
  | m + 1 => Nat.add_le_add (Nat.mul_le_mul_right _ (H _)) (csum_mono T H m)

theorem csum_monoT {T T' : Nat → Nat} (c : Nat → Nat) (H : ∀ k, T k ≤ T' k) :
    ∀ m, csum T c m ≤ csum T' c m
  | 0 => Nat.le_refl _
  | m + 1 => Nat.add_le_add (Nat.mul_le_mul_left _ (H _)) (csum_monoT c H m)

theorem tw_zero_of_gt (g : Nat) (h : Nat → Nat) (n : Nat) (hg : ¬ (1 ≤ g ∧ g ≤ n)) :
    tw g h n = 0 := by rw [tw_eq]; simp [hg]

theorem tsum_eq_csum (h : Nat → Nat) (n : Nat) :
    ∀ L : List Nat, tsum h n L = csum (fun k => tw k h n) (fun k => cnt k L) n
  | [] => by
    simp only [tsum]
    have : ∀ m, csum (fun k => tw k h n) (fun k => cnt k []) m = 0 := by
      intro m; induction m with
      | zero => rfl
      | succ m ih => simp only [csum, cnt, Nat.zero_mul, Nat.zero_add]; exact ih
    rw [this]
  | g :: r => by
    simp only [tsum, cnt]
    rw [csum_add, csum_single, tsum_eq_csum h n r]
    by_cases hg : 1 ≤ g ∧ g ≤ n
    · simp [hg]
    · simp only [hg, ite_false]; rw [tw_zero_of_gt g h n hg]

theorem tw_mono (g : Nat) {h h' : Nat → Nat} :
    ∀ n, (∀ m, m < n → h m ≤ h' m) → tw g h n ≤ tw g h' n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro H
    rw [tw_eq, tw_eq g h']
    by_cases hc : 1 ≤ g ∧ g ≤ n
    · simp only [hc, and_self, ite_true]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (H _ (by omega)))
        (ih (n - g) (by omega) (fun m hm => H m (by omega)))
    · simp only [hc, ite_false]; exact Nat.le_refl _

/-- geometric tail: D · Σ_{j≥1, jk≤n} (D+1)^{n−jk} + 1 ≤ (D+1)^{n−k+1}  (1 ≤ k ≤ n). -/
theorem tw_pow (D k : Nat) (hk : 1 ≤ k) :
    ∀ n, k ≤ n → D * tw k (fun m => (D + 1) ^ m) n + k ≤ k * (D + 1) ^ (n + 1 - k) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro hkn
    rw [tw_eq]
    have hc : 1 ≤ k ∧ k ≤ n := ⟨hk, hkn⟩
    simp only [hc, and_self, ite_true]
    have hpow : 1 ≤ (D + 1) ^ (n - k) := Nat.pow_pos (by omega)
    have e1 : (D + 1) ^ (n + 1 - k) = (D + 1) ^ (n - k) * (D + 1) := by
      rw [show n + 1 - k = (n - k) + 1 by omega, Nat.pow_succ]
    by_cases h2 : k ≤ n - k
    · have ih2 := ih (n - k) (by omega) h2
      have e2 : (D + 1) ^ (n - k + 1 - k) ≤ (D + 1) ^ (n - k) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have := Nat.mul_le_mul_left k e2
      rw [e1, Nat.mul_add]
      have : D * (k * (D + 1) ^ (n - k)) = k * (D + 1) ^ (n - k) * D := by grind
      have : k * ((D + 1) ^ (n - k) * (D + 1)) = k * (D + 1) ^ (n - k) * D + k * (D + 1) ^ (n - k) := by
        grind
      omega
    · rw [tw_zero_of_gt k _ (n - k) (by omega), e1]
      have : D * (k * (D + 1) ^ (n - k) + 0) + k ≤ k * ((D + 1) ^ (n - k) * (D + 1)) := by
        have := Nat.mul_le_mul_left k hpow
        grind
      exact this

theorem geom_sum (D : Nat) : ∀ n, D * sumTo (fun m => (D + 1) ^ m) n + 1 = (D + 1) ^ n
  | 0 => rfl
  | n + 1 => by
    simp only [sumTo]; rw [Nat.mul_add, Nat.pow_succ]
    have := geom_sum D n
    grind

/-! ### the numerical inequality for symbolic D ≥ 7 -/

/-- `Vc r n = Σ_{k=1}^{n} k³ r^{n−k}` -/
def Vc (r : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => r * Vc r n + (n + 1) ^ 3

theorem csum_cube (r n : Nat) :
    ∀ m, m ≤ n → csum (fun k => k ^ 3 * r ^ (n + 1 - k)) (fun _ => 1) m * 1
      = r ^ (n + 1 - m) * Vc r m := by
  intro m
  induction m with
  | zero => intro _; simp [csum, Vc]
  | succ m ih =>
    intro hm
    simp only [csum, Vc, Nat.mul_one] at *
    rw [ih (by omega)]
    have e : r ^ (n + 1 - m) = r ^ (n + 1 - (m + 1)) * r := by
      rw [show n + 1 - m = (n + 1 - (m + 1)) + 1 by omega, Nat.pow_succ]
    rw [e]; grind

theorem four_pow_cube : ∀ j, 7 * (j + 6) ^ 3 ≤ 8 * 4 ^ (j + 4)
  | 0 => by decide
  | j + 1 => by
    have ih := four_pow_cube j
    have e : 4 ^ (j + 1 + 4) = 4 * 4 ^ (j + 4) := by
      rw [show j + 1 + 4 = (j + 4) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have : 7 * (j + 1 + 6) ^ 3 ≤ 4 * (7 * (j + 6) ^ 3) := by grind
    omega

theorem Vc_tail (r : Nat) (hr : 8 ≤ r) : ∀ j, 7 * Vc r (j + 5) + 2 * 4 ^ (j + 4) ≤ 19 * r ^ (j + 4)
  | 0 => by
    simp only [Vc]
    obtain ⟨t, rfl⟩ : ∃ t, r = t + 8 := ⟨r - 8, by omega⟩
    grind
  | j + 1 => by
    have ih := Vc_tail r hr j
    have e : Vc r (j + 1 + 5) = r * Vc r (j + 5) + (j + 6) ^ 3 := rfl
    have e4 : 4 ^ (j + 1 + 4) = 4 * 4 ^ (j + 4) := by
      rw [show j + 1 + 4 = (j + 4) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    have er : r ^ (j + 1 + 4) = r * r ^ (j + 4) := by
      rw [show j + 1 + 4 = (j + 4) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    rw [e, e4, er]
    have h4 := four_pow_cube j
    generalize Vc r (j + 5) = a at *
    generalize 4 ^ (j + 4) = b at *
    generalize r ^ (j + 4) = c at *
    generalize (j + 6) ^ 3 = d at *
    have hmul := Nat.mul_le_mul_left r ih
    have hr4 : 8 * (2 * b) ≤ r * (2 * b) := Nat.mul_le_mul_right _ hr
    have x1 : r * (7 * a + 2 * b) = 7 * (r * a) + r * (2 * b) := by grind
    have x2 : r * (19 * c) = 19 * (r * c) := by grind
    have x3 : 7 * (r * a + d) = 7 * (r * a) + 7 * d := by grind
    rw [x3]; omega

theorem Vc_bound (r : Nat) (hr : 8 ≤ r) : ∀ n, 3 ≤ n → 7 * Vc r n ≤ 19 * r ^ (n - 1)
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, _ => by
    simp only [Vc]
    obtain ⟨t, rfl⟩ : ∃ t, r = t + 8 := ⟨r - 8, by omega⟩
    grind
  | 4, _ => by
    simp only [Vc]
    obtain ⟨t, rfl⟩ : ∃ t, r = t + 8 := ⟨r - 8, by omega⟩
    grind
  | j + 5, _ => by
    have := Vc_tail r hr j
    show 7 * Vc r (j + 5) ≤ 19 * r ^ (j + 4)
    omega

/-- The numerical step: if W + Σ_{k≤n} k³ ≤ Σ_{k≤n} k³ (D+1)^{n+1−k} then
(D+1)ⁿ + D·W ≤ D·n·(D+1)ⁿ + 1, for every D ≥ 7 and n ≥ 1. -/
theorem numeric_step (D n W : Nat) (hD : 7 ≤ D) (hn : 1 ≤ n)
    (hW : W + csum (fun k => k ^ 3) (fun _ => 1) n
        ≤ csum (fun k => k ^ 3 * (D + 1) ^ (n + 1 - k)) (fun _ => 1) n) :
    (D + 1) ^ n + D * W ≤ D * n * (D + 1) ^ n + 1 := by
  match n, hn with
  | 1, _ =>
    simp [csum] at hW
    have : D * W ≤ D * D := Nat.mul_le_mul_left D (by omega)
    grind
  | 2, _ =>
    simp [csum] at hW
    have hW' : W ≤ D * D + 10 * D := by grind
    have := Nat.mul_le_mul_left D hW'
    have h7 : 7 * (D * D) ≤ D * (D * D) := Nat.mul_le_mul_right _ hD
    grind
  | m + 3, _ =>
    have hU := csum_cube (D + 1) (m + 3) (m + 3) (Nat.le_refl _)
    rw [show m + 3 + 1 - (m + 3) = 1 by omega, Nat.pow_one] at hU
    have hV := Vc_bound (D + 1) (by omega) (m + 3) (by omega)
    have eP : (D + 1) ^ (m + 3) = (D + 1) * (D + 1) ^ (m + 3 - 1) := by
      rw [show m + 3 = (m + 3 - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]; rfl
    rw [eP]
    generalize Vc (D + 1) (m + 3) = v at *
    generalize (D + 1) ^ (m + 3 - 1) = c at *
    generalize csum (fun k => k ^ 3) (fun _ => 1) (m + 3) = s at *
    generalize csum (fun k => k ^ 3 * (D + 1) ^ (m + 3 + 1 - k)) (fun _ => 1) (m + 3) = u at *
    rw [Nat.mul_one] at hU; subst hU
    -- W ≤ (D+1) v,  7 v ≤ 19 c
    have h1 : 7 * (D * W) ≤ D * ((D + 1) * 19 * c) := by
      have : 7 * W ≤ (D + 1) * 19 * c := by
        have := Nat.mul_le_mul_left (D + 1) hV
        have : 7 * W ≤ 7 * ((D + 1) * v) := by omega
        grind
      have := Nat.mul_le_mul_left D this
      grind
    have h2 : 7 * ((D + 1) * c) ≤ D * ((D + 1) * c) := Nat.mul_le_mul_right _ hD
    have h3 : 21 * (D * ((D + 1) * c)) ≤ 7 * (D * (m + 3) * ((D + 1) * c)) := by
      have : 21 ≤ 7 * (m + 3) := by omega
      have := Nat.mul_le_mul_right (D * ((D + 1) * c)) this
      grind
    have e3 : D * ((D + 1) * 19 * c) = 19 * (D * ((D + 1) * c)) := by grind
    omega

theorem sumTo_mono {g h : Nat → Nat} : ∀ m, (∀ i, i < m → g i ≤ h i) → sumTo g m ≤ sumTo h m
  | 0, _ => Nat.le_refl _
  | m + 1, H => Nat.add_le_add (sumTo_mono m (fun i hi => H i (by omega))) (H m (by omega))

theorem fock_zero : ∀ L : List Nat, fock L 0 = 1
  | [] => by simp [fock]
  | f :: r => by
    rw [fock_cons, fock_zero r]
    have : ¬ (1 ≤ f ∧ f ≤ 0) := by omega
    split <;> omega

theorem class_tw_bound (D n : Nat) :
    ∀ m, m ≤ n →
      csum (fun k => tw k (fun j => (D + 1) ^ j) n) (fun k => D * (k * k)) m
        + csum (fun k => k ^ 3) (fun _ => 1) m
      ≤ csum (fun k => k ^ 3 * (D + 1) ^ (n + 1 - k)) (fun _ => 1) m
  | 0, _ => Nat.le_refl _
  | m + 1, hm => by
    have ih := class_tw_bound D n m (by omega)
    simp only [csum]
    have ht := tw_pow D (m + 1) (by omega) n hm
    generalize tw (m + 1) (fun j => (D + 1) ^ j) n = a at *
    generalize (D + 1) ^ (n + 1 - (m + 1)) = b at *
    have := Nat.mul_le_mul_left ((m + 1) * (m + 1)) ht
    have e1 : (m + 1) * (m + 1) * (D * a + (m + 1)) = D * ((m + 1) * (m + 1)) * a + (m + 1) ^ 3 := by
      grind
    have e2 : (m + 1) * (m + 1) * ((m + 1) * b) = 1 * ((m + 1) ^ 3 * b) := by grind
    rw [e1, e2] at this
    omega

/-- **κ(D) = ln(D+1) for every D ≥ 7.**  Every bosonic mode list with at most D·k² modes at
frequency k (k ≥ 1; zero frequencies are ignored by `fock`) has at most (D+1)ⁿ Fock states
of energy ≤ n, for every cut-off; the single-quantum count n = 1 attains it. -/
theorem fock_class_le (D : Nat) (hD : 7 ≤ D) (L : List Nat)
    (hdeg : ∀ k, cnt k L ≤ D * (k * k)) : ∀ n, fock L n ≤ (D + 1) ^ n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    cases n with
    | zero => rw [fock_zero]; simp
    | succ n =>
      have E := fock_energy L (n + 1)
      have hS : sumTo (fock L) (n + 1) ≤ sumTo (fun j => (D + 1) ^ j) (n + 1) :=
        sumTo_mono _ (fun i hi => ih i hi)
      have hT : tsum (fock L) (n + 1) L
          ≤ csum (fun k => tw k (fun j => (D + 1) ^ j) (n + 1)) (fun k => D * (k * k)) (n + 1) := by
        rw [tsum_eq_csum]
        exact Nat.le_trans
          (csum_monoT _ (fun k => tw_mono k (n + 1) (fun m hm => ih m hm)) _)
          (csum_mono _ hdeg _)
      have hW := class_tw_bound D (n + 1) (n + 1) (Nat.le_refl _)
      have hnum := numeric_step D (n + 1) _ hD (by omega) hW
      have hg := geom_sum D (n + 1)
      generalize csum (fun k => tw k (fun j => (D + 1) ^ j) (n + 1)) (fun k => D * (k * k)) (n + 1)
        = W at *
      generalize sumTo (fun j => (D + 1) ^ j) (n + 1) = S at *
      generalize (D + 1) ^ (n + 1) = P at *
      have h1 : D * ((n + 1) * fock L (n + 1)) ≤ D * S + D * W := by
        rw [E, ← Nat.mul_add]; exact Nat.mul_le_mul_left D (Nat.add_le_add hS hT)
      have h2 : D * (n + 1) * fock L (n + 1) ≤ D * (n + 1) * P := by
        have : D * ((n + 1) * fock L (n + 1)) = D * (n + 1) * fock L (n + 1) := by grind
        omega
      exact Nat.le_of_mul_le_mul_left h2 (Nat.mul_pos (by omega) (by omega))

theorem fock_rep_one : ∀ c, fock (List.replicate c 1) 1 = c + 1
  | 0 => by simp [fock]
  | c + 1 => by
    rw [List.replicate_succ, fock_cons, fock_rep_one c]
    simp [fock_zero]

/-- **Optimal constant of the class D, all D ≥ 7:** F_L(n) ≤ (D+1)ⁿ for every L in the class
and every n, with equality at n = 1 for the extremal list.  Hence κ(D) = ln(D+1). -/
theorem kappa_ge7 (D : Nat) (hD : 7 ≤ D) :
    (∀ (L : List Nat), (∀ k, cnt k L ≤ D * (k * k)) → ∀ n, fock L n ≤ (D + 1) ^ n) ∧
    fock (modesD D 1) 1 = D + 1 := by
  refine ⟨fun L hdeg n => fock_class_le D hD L hdeg n, ?_⟩
  have : modesD D 1 = List.replicate D 1 := by simp [modesD]
  rw [this]; exact fock_rep_one D


/-! ## Part X. The sharp constant of the Maxwell field: F⁶ ≤ 660ⁿ, attained at n = 6

`maxwellModes N` lists the photon modes on S³_R (frequency k c/R, 2(k² − 1) modes, 2 ≤ k ≤ N;
the degeneracy is derived in the Mathlib package, `APEX.S3.Maxwell.maxwell_degeneracy`).
Method as for the scalar: a product bound for k ≤ 20, a tail bound for k > 20 by comparison
with twice the scalar tail, and exact values for n < 27 from the verified dynamic programme,
evaluated in stages (one frequency at a time) so that each kernel check stays small. -/

/-- the dynamic programme started from a given row -/
def compRowFrom (row : List Nat) : List Nat → List Nat
  | [] => row
  | f :: r => go f (compRowFrom row r).reverse []

theorem compRow_append (m : Nat) : ∀ (A B : List Nat), compRow (A ++ B) m = compRowFrom (compRow B m) A
  | [], _ => rfl
  | f :: A, B => by
    simp only [List.cons_append, compRow, compRowFrom]; rw [compRow_append m A B]

/-- the photon modes with frequency in (M, N] -/
def mhi (M : Nat) : Nat → List Nat
  | 0 => []
  | N + 1 => if M < N + 1 then List.replicate (2 * ((N + 1) * (N + 1) - 1)) (N + 1) ++ mhi M N else []

theorem maxwell_split (M : Nat) : ∀ N, M ≤ N → maxwellModes N = mhi M N ++ maxwellModes M
  | 0, h => by have : M = 0 := by omega
               subst this; rfl
  | N + 1, h => by
    by_cases hM : M = N + 1
    · subst hM; simp [mhi]
    · have : M < N + 1 := by omega
      simp only [maxwellModes, mhi, this, ite_true, List.append_assoc]
      rw [maxwell_split M N (by omega)]

theorem mhi_gt (M : Nat) : ∀ N, ∀ g ∈ mhi M N, M < g
  | 0 => by simp [mhi]
  | N + 1 => by
    intro g hg
    unfold mhi at hg
    by_cases h : M < N + 1
    · simp only [h, ite_true, List.mem_append] at hg
      rcases hg with hg | hg
      · rw [List.eq_of_mem_replicate hg]; exact h
      · exact mhi_gt M N g hg
    · simp [h] at hg

theorem mhi_cnt (M k : Nat) : ∀ N, cnt k (mhi M N) ≤ 2 * cnt k (hiFrom M N)
  | 0 => by simp [mhi, hiFrom, cnt]
  | N + 1 => by
    have ih := mhi_cnt M k N
    unfold mhi hiFrom
    by_cases h : M < N + 1
    · simp only [h, ite_true, cnt_append, cnt_replicate]
      generalize (N + 1) * (N + 1) = s
      split <;> omega
    · simp [h, cnt]

/-- photon tail: 500 · Σ_{k>20} 2(k²−1) 2^{n−k} ≤ 2ⁿ -/
theorem tail_mx (N n : Nat) : 500 * gsum (fun m => 2 ^ m) n (mhi 20 N) ≤ 2 ^ n := by
  have t := tail_small N n
  rw [gsum_eq_wsum] at t ⊢
  have hw := wsum_mono (fun m => 2 ^ m) n (c := fun k => cnt k (mhi 20 N))
    (c' := fun k => cnt k (hiFrom 20 N) + cnt k (hiFrom 20 N))
    (fun k => by have := mhi_cnt 20 k N; omega) n
  rw [wsum_add] at hw
  omega

set_option maxRecDepth 100000 in
/-- Π_{2 ≤ k ≤ 20} (1 − 2^{-k})^{-2(k²−1)} ≤ 34882.739 -/
theorem mx_low_const : 1000 * prodP (maxwellModes 20) ≤ 34882739 * prodD (maxwellModes 20) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem mx_low_pos : 0 < prodD (maxwellModes 20) := by decide +kernel

theorem mx_low (n : Nat) : 1000 * fock (maxwellModes 20) n ≤ 34882739 * 2 ^ n := by
  have h := fock_prod_bound (maxwellModes 20) n
  have hc := mx_low_const
  have hD := mx_low_pos
  have : (1000 * fock (maxwellModes 20) n) * prodD (maxwellModes 20)
      ≤ (34882739 * 2 ^ n) * prodD (maxwellModes 20) := by
    calc (1000 * fock (maxwellModes 20) n) * prodD (maxwellModes 20)
        = 1000 * (fock (maxwellModes 20) n * prodD (maxwellModes 20)) := by rw [Nat.mul_assoc]
      _ ≤ 1000 * (prodP (maxwellModes 20) * 2 ^ n) := Nat.mul_le_mul_left _ h
      _ = (1000 * prodP (maxwellModes 20)) * 2 ^ n := by rw [Nat.mul_assoc]
      _ ≤ (34882739 * prodD (maxwellModes 20)) * 2 ^ n := Nat.mul_le_mul_right _ hc
      _ = (34882739 * 2 ^ n) * prodD (maxwellModes 20) := by grind
  exact Nat.le_of_mul_le_mul_right this hD

/-- **Uniform constant (Maxwell).** For every cut-off N ≥ 20: 499000·F(n) ≤ 17441369500·2ⁿ. -/
theorem mx_two_pow (N : Nat) (hN : 20 ≤ N) (n : Nat) :
    499000 * fock (maxwellModes N) n ≤ 17441369500 * 2 ^ n := by
  rw [maxwell_split 20 N hN]
  induction n using Nat.strongRecOn with
  | _ n ih =>
    have h1 := fock_le_step_high (mhi 20 N) (maxwellModes 20) n
    have h2 : gsum (fock (mhi 20 N ++ maxwellModes 20)) n (mhi 20 N)
        ≤ gsum (fun m => 17441369500 * 2 ^ m / 499000) n (mhi 20 N) :=
      gsum_mono (fun m hm => (Nat.le_div_iff_mul_le (by decide)).2
        (by rw [Nat.mul_comm]; exact ih m hm)) _
    have h3 : ∀ L : List Nat, 499000 * gsum (fun m => 17441369500 * 2 ^ m / 499000) n L
        ≤ 17441369500 * gsum (fun m => 2 ^ m) n L := by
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
    have h4 := tail_mx N n
    have h5 := mx_low n
    have h6 := h3 (mhi 20 N)
    have h7 : 499000 * gsum (fock (mhi 20 N ++ maxwellModes 20)) n (mhi 20 N)
        ≤ 499000 * gsum (fun m => 17441369500 * 2 ^ m / 499000) n (mhi 20 N) :=
      Nat.mul_le_mul_left _ h2
    have h8 : 34882739 * (500 * gsum (fun m => 2 ^ m) n (mhi 20 N)) ≤ 34882739 * 2 ^ n :=
      Nat.mul_le_mul_left _ h4
    omega

theorem mx_big : ∀ j, 17441369500 ^ 6 * 64 ^ (27 + j) ≤ 499000 ^ 6 * 660 ^ (27 + j)
  | 0 => by decide +kernel
  | j + 1 => by
    have ih := mx_big j
    have e : 27 + (j + 1) = (27 + j) + 1 := by omega
    rw [e, Nat.pow_succ, Nat.pow_succ]
    have := Nat.mul_le_mul ih (show 64 ≤ 660 by decide)
    rw [Nat.mul_assoc, Nat.mul_assoc] at this; exact this

set_option maxRecDepth 100000 in
theorem mxrow_0 : compRow (maxwellModes 0) 27 = [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] := by decide +kernel

set_option maxRecDepth 100000 in
theorem mxrow_1 : compRow (maxwellModes 1) 27 = [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] := by
  show compRow (List.replicate (2 * (1 * 1 - 1)) 1 ++ maxwellModes 0) 27 = _
  rw [compRow_append, mxrow_0]; decide +kernel

set_option maxRecDepth 100000 in
theorem mxrow_2 : compRow (maxwellModes 2) 27 = [27132, 18564, 18564, 12376, 12376, 8008, 8008, 5005, 5005, 3003, 3003, 1716, 1716, 924, 924, 462, 462, 210, 210, 84, 84, 28, 28, 7, 7, 1, 1] := by
  show compRow (List.replicate (2 * (2 * 2 - 1)) 2 ++ maxwellModes 1) 27 = _
  rw [compRow_append, mxrow_1]; decide +kernel

set_option maxRecDepth 100000 in
theorem mxrow_3 : compRow (maxwellModes 3) 27 = [37181618, 23915702, 15307190, 9708920, 6037832, 3742136, 2294344, 1369669, 817861, 481707, 273195, 156240, 87648, 46464, 25296, 13342, 6430, 3322, 1610, 668, 332, 140, 44, 23, 7, 1, 1] := by
  show compRow (List.replicate (2 * (3 * 3 - 1)) 3 ++ maxwellModes 2) 27 = _
  rw [compRow_append, mxrow_2]; decide +kernel

set_option maxRecDepth 100000 in
theorem mxrow_4 : compRow (maxwellModes 4) 27 = [1400214735, 767150217, 416388969, 223361358, 118756014, 62283282, 32317170, 16515339, 8370411, 4155677, 2039885, 981200, 469648, 216184, 99016, 44077, 19645, 7987, 3395, 1358, 542, 170, 74, 23, 7, 1, 1] := by
  show compRow (List.replicate (2 * (4 * 4 - 1)) 4 ++ maxwellModes 3) 27 = _
  rw [compRow_append, mxrow_3]; decide +kernel

set_option maxRecDepth 100000 in
theorem mxrow_5 : compRow (maxwellModes 5) 27 = [7790670991, 3902389537, 1936469089, 951663170, 463037426, 222905414, 106099190, 49901555, 23190563, 10642653, 4812573, 2143680, 940048, 406192, 172432, 71269, 28981, 11539, 4499, 1694, 590, 218, 74, 23, 7, 1, 1] := by
  show compRow (List.replicate (2 * (5 * 5 - 1)) 5 ++ maxwellModes 4) 27 = _
  rw [compRow_append, mxrow_4]; decide +kernel

set_option maxRecDepth 100000 in
theorem mxrow_6 : compRow (maxwellModes 6) 27 = [17829572941, 8507004097, 4024578049, 1886753865, 876348681, 403009149, 183500045, 82604225, 36786593, 16173213, 7025133, 3008565, 1272373, 527257, 216217, 86529, 34161, 13149, 4989, 1764, 660, 218, 74, 23, 7, 1, 1] := by
  show compRow (List.replicate (2 * (6 * 6 - 1)) 6 ++ maxwellModes 5) 27 = _
  rw [compRow_append, mxrow_5]; decide +kernel

set_option maxRecDepth 100000 in
theorem mxrow_7 : compRow (maxwellModes 7) 27 = [26799441821, 12452651153, 5739758321, 2623453049, 1188551801, 533522237, 237189677, 104376065, 45437921, 19559757, 8320029, 3492165, 1446373, 590617, 237145, 93633, 36369, 13821, 5085, 1860, 660, 218, 74, 23, 7, 1, 1] := by
  show compRow (List.replicate (2 * (7 * 7 - 1)) 7 ++ maxwellModes 6) 27 = _
  rw [compRow_append, mxrow_6]; decide +kernel

set_option maxRecDepth 100000 in
theorem mxrow_8 : compRow (maxwellModes 8) 27 = [32817997868, 15028103732, 6829108436, 3078347699, 1376075459, 609684197, 267662021, 116357846, 50076422, 21309204, 8968740, 3726525, 1529533, 618085, 246469, 96531, 37251, 13947, 5211, 1860, 660, 218, 74, 23, 7, 1, 1] := by
  show compRow (List.replicate (2 * (8 * 8 - 1)) 8 ++ maxwellModes 7) 27 = _
  rw [compRow_append, mxrow_7]; decide +kernel

set_option maxRecDepth 100000 in
theorem mxrow_9 : compRow (maxwellModes 9) 27 = [36294588188, 16487058932, 7433853236, 3325880819, 1475922179, 649415477, 283197141, 122330886, 52320822, 22142964, 9266340, 3832125, 1564413, 629925, 250149, 97651, 37411, 14107, 5211, 1860, 660, 218, 74, 23, 7, 1, 1] := by
  show compRow (List.replicate (2 * (9 * 9 - 1)) 9 ++ maxwellModes 8) 27 = _
  rw [compRow_append, mxrow_8]; decide +kernel

set_option maxRecDepth 100000 in
theorem mxrow_10 : compRow (maxwellModes 10) 27 = [38142326168, 17250114500, 7745064884, 3451059092, 1525589588, 668770076, 290624220, 125124072, 53352600, 22511244, 9397020, 3875289, 1579065, 634479, 251535, 97849, 37609, 14107, 5211, 1860, 660, 218, 74, 23, 7, 1, 1] := by
  show compRow (List.replicate (2 * (10 * 10 - 1)) 10 ++ maxwellModes 9) 27 = _
  rw [compRow_append, mxrow_9]; decide +kernel

set_option maxRecDepth 100000 in
theorem mxrow_11 : compRow (maxwellModes 11) 27 = [39074535608, 17629755260, 7897542284, 3511456412, 1549102268, 677796236, 294009900, 126374712, 53799000, 22669644, 9449340, 3893049, 1584585, 636159, 251775, 98089, 37609, 14107, 5211, 1860, 660, 218, 74, 23, 7, 1, 1] := by
  show compRow (List.replicate (2 * (11 * 11 - 1)) 11 ++ maxwellModes 10) 27 = _
  rw [compRow_append, mxrow_10]; decide +kernel

set_option maxRecDepth 100000 in
theorem mxrow_12 : compRow (maxwellModes 12) 27 = [39528014205, 17811737775, 7969590975, 3539509866, 1559858442, 681830838, 295500246, 126906672, 53987760, 22731992, 9470504, 3899627, 1586587, 636445, 252061, 98089, 37609, 14107, 5211, 1860, 660, 218, 74, 23, 7, 1, 1] := by
  show compRow (List.replicate (2 * (12 * 12 - 1)) 12 ++ maxwellModes 11) 27 = _
  rw [compRow_append, mxrow_11]; decide +kernel

set_option maxRecDepth 100000 in
theorem mxrow_13 : compRow (maxwellModes 13) 27 = [39741916341, 17896430271, 8002548879, 3552146490, 1564598394, 683581734, 296125206, 127128432, 54061008, 22756856, 9478232, 3901979, 1586923, 636781, 252061, 98089, 37609, 14107, 5211, 1860, 660, 218, 74, 23, 7, 1, 1] := by
  show compRow (List.replicate (2 * (13 * 13 - 1)) 13 ++ maxwellModes 12) 27 = _
  rw [compRow_append, mxrow_12]; decide +kernel

set_option maxRecDepth 100000 in
theorem mxrow_14 : compRow (maxwellModes 14) 27 = [39840220131, 17934684981, 8017216389, 3557648220, 1566630684, 684307134, 296382606, 127213452, 54089868, 22765826, 9480962, 3902369, 1587313, 636781, 252061, 98089, 37609, 14107, 5211, 1860, 660, 218, 74, 23, 7, 1, 1] := by
  show compRow (List.replicate (2 * (14 * 14 - 1)) 14 ++ maxwellModes 13) 27 = _
  rw [compRow_append, mxrow_13]; decide +kernel

set_option maxRecDepth 100000 in
theorem mxrow_15 : compRow (maxwellModes 15) 27 = [39884164003, 17951533813, 8023536325, 3559982748, 1567463964, 684602814, 296480270, 127246604, 54100172, 22768962, 9481410, 3902817, 1587313, 636781, 252061, 98089, 37609, 14107, 5211, 1860, 660, 218, 74, 23, 7, 1, 1] := by
  show compRow (List.replicate (2 * (15 * 15 - 1)) 15 ++ maxwellModes 14) 27 = _
  rw [compRow_append, mxrow_14]; decide +kernel

set_option maxRecDepth 100000 in
theorem mxrow_16 : compRow (maxwellModes 16) 27 = [39903344593, 17958728383, 8026193935, 3560931348, 1567800564, 684713994, 296518010, 127258334, 54103742, 22769472, 9481920, 3902817, 1587313, 636781, 252061, 98089, 37609, 14107, 5211, 1860, 660, 218, 74, 23, 7, 1, 1] := by
  show compRow (List.replicate (2 * (16 * 16 - 1)) 16 ++ maxwellModes 15) 27 = _
  rw [compRow_append, mxrow_15]; decide +kernel

set_option maxRecDepth 100000 in
theorem mxrow_17 : compRow (maxwellModes 17) 27 = [39911470225, 17961729919, 8027265295, 3561311508, 1567926132, 684756618, 296531258, 127262366, 54104318, 22770048, 9481920, 3902817, 1587313, 636781, 252061, 98089, 37609, 14107, 5211, 1860, 660, 218, 74, 23, 7, 1, 1] := by
  show compRow (List.replicate (2 * (17 * 17 - 1)) 17 ++ maxwellModes 16) 27 = _
  rw [compRow_append, mxrow_16]; decide +kernel

set_option maxRecDepth 100000 in
theorem mxrow_18 : compRow (maxwellModes 18) 27 = [39914836531, 17962931479, 8027691655, 3561452336, 1567973936, 684771476, 296535780, 127263012, 54104964, 22770048, 9481920, 3902817, 1587313, 636781, 252061, 98089, 37609, 14107, 5211, 1860, 660, 218, 74, 23, 7, 1, 1] := by
  show compRow (List.replicate (2 * (18 * 18 - 1)) 18 ++ maxwellModes 17) 27 = _
  rw [compRow_append, mxrow_17]; decide +kernel

set_option maxRecDepth 100000 in
theorem mxrow_19 : compRow (maxwellModes 19) 27 = [39916175731, 17963406679, 8027848615, 3561505616, 1567990496, 684776516, 296536500, 127263732, 54104964, 22770048, 9481920, 3902817, 1587313, 636781, 252061, 98089, 37609, 14107, 5211, 1860, 660, 218, 74, 23, 7, 1, 1] := by
  show compRow (List.replicate (2 * (19 * 19 - 1)) 19 ++ maxwellModes 18) 27 = _
  rw [compRow_append, mxrow_18]; decide +kernel

set_option maxRecDepth 100000 in
theorem mxrow_20 : compRow (maxwellModes 20) 27 = [39916702411, 17963580643, 8027907667, 3561523970, 1567996082, 684777314, 296537298, 127263732, 54104964, 22770048, 9481920, 3902817, 1587313, 636781, 252061, 98089, 37609, 14107, 5211, 1860, 660, 218, 74, 23, 7, 1, 1] := by
  show compRow (List.replicate (2 * (20 * 20 - 1)) 20 ++ maxwellModes 19) 27 = _
  rw [compRow_append, mxrow_19]; decide +kernel

set_option maxRecDepth 100000 in
theorem mxrow_21 : compRow (maxwellModes 21) 27 = [39916894251, 17963645763, 8027927907, 3561530130, 1567996962, 684778194, 296537298, 127263732, 54104964, 22770048, 9481920, 3902817, 1587313, 636781, 252061, 98089, 37609, 14107, 5211, 1860, 660, 218, 74, 23, 7, 1, 1] := by
  show compRow (List.replicate (2 * (21 * 21 - 1)) 21 ++ maxwellModes 20) 27 = _
  rw [compRow_append, mxrow_20]; decide +kernel

set_option maxRecDepth 100000 in
theorem mxrow_22 : compRow (maxwellModes 22) 27 = [39916965735, 17963667981, 8027934669, 3561531096, 1567997928, 684778194, 296537298, 127263732, 54104964, 22770048, 9481920, 3902817, 1587313, 636781, 252061, 98089, 37609, 14107, 5211, 1860, 660, 218, 74, 23, 7, 1, 1] := by
  show compRow (List.replicate (2 * (22 * 22 - 1)) 22 ++ maxwellModes 21) 27 = _
  rw [compRow_append, mxrow_21]; decide +kernel

set_option maxRecDepth 100000 in
theorem mxrow_23 : compRow (maxwellModes 23) 27 = [39916990023, 17963675373, 8027935725, 3561532152, 1567997928, 684778194, 296537298, 127263732, 54104964, 22770048, 9481920, 3902817, 1587313, 636781, 252061, 98089, 37609, 14107, 5211, 1860, 660, 218, 74, 23, 7, 1, 1] := by
  show compRow (List.replicate (2 * (23 * 23 - 1)) 23 ++ maxwellModes 22) 27 = _
  rw [compRow_append, mxrow_22]; decide +kernel

set_option maxRecDepth 100000 in
theorem mxrow_24 : compRow (maxwellModes 24) 27 = [39916998073, 17963676523, 8027936875, 3561532152, 1567997928, 684778194, 296537298, 127263732, 54104964, 22770048, 9481920, 3902817, 1587313, 636781, 252061, 98089, 37609, 14107, 5211, 1860, 660, 218, 74, 23, 7, 1, 1] := by
  show compRow (List.replicate (2 * (24 * 24 - 1)) 24 ++ maxwellModes 23) 27 = _
  rw [compRow_append, mxrow_23]; decide +kernel

set_option maxRecDepth 100000 in
theorem mxrow_25 : compRow (maxwellModes 25) 27 = [39916999321, 17963677771, 8027936875, 3561532152, 1567997928, 684778194, 296537298, 127263732, 54104964, 22770048, 9481920, 3902817, 1587313, 636781, 252061, 98089, 37609, 14107, 5211, 1860, 660, 218, 74, 23, 7, 1, 1] := by
  show compRow (List.replicate (2 * (25 * 25 - 1)) 25 ++ maxwellModes 24) 27 = _
  rw [compRow_append, mxrow_24]; decide +kernel

set_option maxRecDepth 100000 in
theorem mxrow_26 : compRow (maxwellModes 26) 27 = [39917000671, 17963677771, 8027936875, 3561532152, 1567997928, 684778194, 296537298, 127263732, 54104964, 22770048, 9481920, 3902817, 1587313, 636781, 252061, 98089, 37609, 14107, 5211, 1860, 660, 218, 74, 23, 7, 1, 1] := by
  show compRow (List.replicate (2 * (26 * 26 - 1)) 26 ++ maxwellModes 25) 27 = _
  rw [compRow_append, mxrow_25]; decide +kernel

set_option maxRecDepth 100000 in
theorem mxrow_ok : ∀ n, n < 27 → ([39917000671, 17963677771, 8027936875, 3561532152, 1567997928, 684778194, 296537298, 127263732, 54104964, 22770048, 9481920, 3902817, 1587313, 636781, 252061, 98089, 37609, 14107, 5211, 1860, 660, 218, 74, 23, 7, 1, 1] : List Nat).getD (26 - n) 0 ^ 6 ≤ 660 ^ n := by
  decide +kernel

theorem mx26_small (n : Nat) (hn : n < 27) : fock (maxwellModes 26) n ^ 6 ≤ 660 ^ n := by
  rw [fock_eq_row (maxwellModes 26) 27 n hn, mxrow_26]
  have e : 27 - 1 - n = 26 - n := by omega
  rw [e]; exact mxrow_ok n hn

theorem mx26_six : fock (maxwellModes 26) 6 = 660 := by
  rw [fock_eq_row (maxwellModes 26) 27 6 (by omega), mxrow_26]; rfl

/-- **Sharp Bekenstein-type bound for the Maxwell field on S³_R.**  For every cut-off N and
every energy budget n·ħc/R, the number F of photon Fock states satisfies F⁶ ≤ 660ⁿ,
i.e. ln F ≤ (ln 660 / 6)·E R/(ħc) ≈ 1.0820·E R/(ħc). -/
theorem maxwell_sharp (N n : Nat) : fock (maxwellModes N) n ^ 6 ≤ 660 ^ n := by
  by_cases hn : n < 27
  · by_cases hN : 26 ≤ N
    · have : fock (maxwellModes N) n = fock (maxwellModes 26) n := by
        rw [maxwell_split 26 N hN]
        exact fock_append_big _ _ _ (fun g hg => by have := mhi_gt 26 N g hg; omega)
      rw [this]; exact mx26_small n hn
    · have h1 : fock (maxwellModes N) n ≤ fock (maxwellModes 26) n := by
        rw [maxwell_split N 26 (by omega)]; exact fock_le_append _ _ _
      exact Nat.le_trans (Nat.pow_le_pow_left h1 6) (mx26_small n hn)
  · obtain ⟨j, rfl⟩ : ∃ j, n = 27 + j := ⟨n - 27, by omega⟩
    have hF : fock (maxwellModes N) (27 + j) ≤ fock (maxwellModes (max N 20)) (27 + j) := by
      rw [maxwell_split N (max N 20) (by omega)]; exact fock_le_append _ _ _
    have h1 := mx_two_pow (max N 20) (by omega) (27 + j)
    have h2 : (499000 * fock (maxwellModes N) (27 + j)) ^ 6 ≤ (17441369500 * 2 ^ (27 + j)) ^ 6 :=
      Nat.pow_le_pow_left (Nat.le_trans (Nat.mul_le_mul_left _ hF) h1) 6
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (27 + j) 6, Nat.pow_mul] at h2
    have h3 := mx_big j
    have h4 : 499000 ^ 6 * fock (maxwellModes N) (27 + j) ^ 6 ≤ 499000 ^ 6 * 660 ^ (27 + j) :=
      Nat.le_trans h2 (by simpa using h3)
    exact Nat.le_of_mul_le_mul_left h4 (by decide)

/-- The constant is attained: F(6) = 660 for every cut-off N ≥ 6. -/
theorem maxwell_six (N : Nat) (hN : 6 ≤ N) : fock (maxwellModes N) 6 = 660 := by
  by_cases h : 26 ≤ N
  · rw [maxwell_split 26 N h, fock_append_big _ _ _ (fun g hg => by have := mhi_gt 26 N g hg; omega)]
    exact mx26_six
  · rw [← mx26_six, maxwell_split N 26 (by omega)]
    exact (fock_append_big _ _ _ (fun g hg => by have := mhi_gt N 26 g hg; omega)).symm

/-- Maxwell field, end to end: the photon Fock states with energy ≤ n ħc/R are exactly the
listed occupation vectors, and their number F obeys F⁶ ≤ 660ⁿ with equality at n = 6. -/
theorem maxwell_end_to_end (N n : Nat) :
    (vecs (maxwellModes N) n).Nodup ∧
    (∀ v, v ∈ vecs (maxwellModes N) n ↔
      v.length = (maxwellModes N).length ∧ energy (maxwellModes N) v ≤ n) ∧
    (vecs (maxwellModes N) n).length ^ 6 ≤ 660 ^ n ∧
    (6 ≤ N → (vecs (maxwellModes N) 6).length = 660) := by
  refine ⟨nodup_vecs _ _, mem_vecs _ (maxwell_pos N) n, ?_, fun h => ?_⟩
  · rw [length_vecs _ (maxwell_pos N)]; exact maxwell_sharp N n
  · rw [length_vecs _ (maxwell_pos N)]; exact maxwell_six N h


/-! ## Part XI. The sharp constant of the Dirac field with Pauli exclusion: F³ ≤ 9ⁿ, attained at n = 3

Units ħc/(2R).  Method: a product (generating-function) bound at ratio 4/7 for the levels
k ≤ 12 (energies ≤ 27), a geometric tail bound for k ≥ 13, and exact values for n < 28 from a
verified fermionic dynamic programme, evaluated one level at a time. -/

theorem fockF_cons (f : Nat) (r : List Nat) (n : Nat) :
    fockF (f :: r) n = fockF r n + if 1 ≤ f ∧ f ≤ n then fockF r (n - f) else 0 := rfl

theorem fockF_le_cons (f : Nat) (r : List Nat) (n : Nat) : fockF r n ≤ fockF (f :: r) n := by
  rw [fockF_cons]; omega

theorem fockF_le_append : ∀ (h L : List Nat) (n : Nat), fockF L n ≤ fockF (h ++ L) n
  | [], _, _ => Nat.le_refl _
  | f :: h, L, n => Nat.le_trans (fockF_le_append h L n) (fockF_le_cons f (h ++ L) n)

theorem fockF_append_big : ∀ (h L : List Nat) (n : Nat), (∀ g ∈ h, n < g) →
    fockF (h ++ L) n = fockF L n
  | [], _, _, _ => rfl
  | f :: h, L, n, H => by
    show fockF (f :: (h ++ L)) n = _
    rw [fockF_cons]
    have hf : ¬ (1 ≤ f ∧ f ≤ n) := by have := H f (by simp); omega
    simp only [hf, ite_false, Nat.add_zero]
    exact fockF_append_big h L n (fun g hg => H g (by simp [hg]))

theorem fockF_le_step_high : ∀ (h L : List Nat) (n : Nat),
    fockF (h ++ L) n ≤ fockF L n + gsum (fockF (h ++ L)) n h
  | [], L, n => by simp [gsum]
  | f :: h, L, n => by
    have ih := fockF_le_step_high h L n
    have hm : gsum (fockF (h ++ L)) n h ≤ gsum (fockF (f :: (h ++ L))) n h :=
      gsum_mono (fun m _ => fockF_le_cons f (h ++ L) m) h
    show fockF (f :: (h ++ L)) n ≤ _
    rw [fockF_cons]; simp only [List.cons_append, gsum]
    by_cases hf : 1 ≤ f ∧ f ≤ n
    · simp only [hf, and_self, ite_true]
      have := fockF_le_cons f (h ++ L) (n - f)
      omega
    · simp only [hf, ite_false, Nat.add_zero]; omega

/-! ### product bound at ratio 4/7: F(n)·Π 7^f·4ⁿ ≤ Π (7^f + 4^f)·7ⁿ -/

def prodQ : List Nat → Nat
  | [] => 1
  | f :: r => 7 ^ f * prodQ r

def prodS : List Nat → Nat
  | [] => 1
  | f :: r => (7 ^ f + 4 ^ f) * prodS r

theorem fockF_prod_bound : ∀ (L : List Nat) (n : Nat),
    fockF L n * prodQ L * 4 ^ n ≤ prodS L * 7 ^ n
  | [], n => by simp [fockF, prodQ, prodS]; exact Nat.pow_le_pow_left (by decide) n
  | f :: r, n => by
    have ih1 := fockF_prod_bound r n
    rw [fockF_cons]; simp only [prodQ, prodS]
    by_cases hf : 1 ≤ f ∧ f ≤ n
    · simp only [hf, and_self, ite_true]
      have ih2 := fockF_prod_bound r (n - f)
      have e4 : 4 ^ n = 4 ^ f * 4 ^ (n - f) := by rw [← Nat.pow_add]; congr 1; omega
      have e7 : 7 ^ n = 7 ^ f * 7 ^ (n - f) := by rw [← Nat.pow_add]; congr 1; omega
      have a1 : fockF r n * (7 ^ f * prodQ r) * 4 ^ n = 7 ^ f * (fockF r n * prodQ r * 4 ^ n) := by
        grind
      have a2 : fockF r (n - f) * (7 ^ f * prodQ r) * 4 ^ n
          = 4 ^ f * 7 ^ f * (fockF r (n - f) * prodQ r * 4 ^ (n - f)) := by rw [e4]; grind
      have b1 := Nat.mul_le_mul_left (7 ^ f) ih1
      have b2 := Nat.mul_le_mul_left (4 ^ f * 7 ^ f) ih2
      have c1 : 7 ^ f * (prodS r * 7 ^ n) + 4 ^ f * 7 ^ f * (prodS r * 7 ^ (n - f))
          = (7 ^ f + 4 ^ f) * prodS r * 7 ^ n := by rw [e7]; grind
      rw [Nat.add_mul, Nat.add_mul, a1, a2]; omega
    · simp only [hf, ite_false, Nat.add_zero]
      have a1 : fockF r n * (7 ^ f * prodQ r) * 4 ^ n = 7 ^ f * (fockF r n * prodQ r * 4 ^ n) := by
        grind
      rw [a1]
      calc 7 ^ f * (fockF r n * prodQ r * 4 ^ n) ≤ 7 ^ f * (prodS r * 7 ^ n) :=
            Nat.mul_le_mul_left _ ih1
        _ ≤ (7 ^ f + 4 ^ f) * prodS r * 7 ^ n := by
            rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

set_option maxRecDepth 100000 in
/-- Π_{k ≤ 12} (1 + (4/7)^{2k+3})^{4(k+1)(k+2)} ≤ 110.877 -/
theorem dl_const : 1000 * prodS (diracModes 13) ≤ 110877 * prodQ (diracModes 13) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem dl_pos : 0 < prodQ (diracModes 13) := by decide +kernel

theorem dirac_low (n : Nat) : 1000 * fockF (diracModes 13) n * 4 ^ n ≤ 110877 * 7 ^ n := by
  have h := fockF_prod_bound (diracModes 13) n
  have hc := dl_const
  have hD := dl_pos
  have : (1000 * fockF (diracModes 13) n * 4 ^ n) * prodQ (diracModes 13)
      ≤ (110877 * 7 ^ n) * prodQ (diracModes 13) := by
    calc (1000 * fockF (diracModes 13) n * 4 ^ n) * prodQ (diracModes 13)
        = 1000 * (fockF (diracModes 13) n * prodQ (diracModes 13) * 4 ^ n) := by grind
      _ ≤ 1000 * (prodS (diracModes 13) * 7 ^ n) := Nat.mul_le_mul_left _ h
      _ = (1000 * prodS (diracModes 13)) * 7 ^ n := by rw [Nat.mul_assoc]
      _ ≤ (110877 * prodQ (diracModes 13)) * 7 ^ n := Nat.mul_le_mul_right _ hc
      _ = (110877 * 7 ^ n) * prodQ (diracModes 13) := by grind
  exact Nat.le_of_mul_le_mul_right this hD

/-! ### the Dirac levels k ≥ M and the geometric tail -/

/-- Dirac levels M ≤ k < K -/
def dhi (M : Nat) : Nat → List Nat
  | 0 => []
  | K + 1 => if M < K + 1 then List.replicate (4 * ((K + 1) * (K + 2))) (2 * K + 3) ++ dhi M K else []

theorem dirac_split (M : Nat) : ∀ K, M ≤ K → diracModes K = dhi M K ++ diracModes M
  | 0, h => by have : M = 0 := by omega
               subst this; rfl
  | K + 1, h => by
    by_cases hM : M = K + 1
    · subst hM; simp [dhi]
    · have : M < K + 1 := by omega
      simp only [diracModes, dhi, this, ite_true, List.append_assoc]
      rw [dirac_split M K (by omega)]

theorem dhi_ge (M : Nat) : ∀ K, ∀ g ∈ dhi M K, 2 * M + 3 ≤ g
  | 0 => by simp [dhi]
  | K + 1 => by
    intro g hg
    unfold dhi at hg
    by_cases h : M < K + 1
    · simp only [h, ite_true, List.mem_append] at hg
      rcases hg with hg | hg
      · rw [List.eq_of_mem_replicate hg]; omega
      · exact dhi_ge M K g hg
    · simp [h] at hg

theorem dhi_le (M : Nat) : ∀ K, K ≤ M → dhi M K = []
  | 0, _ => rfl
  | K + 1, h => by simp [dhi]; omega

/-- tail potential: 5000 · Σ_{tail, g ≤ n} 4^g 7^{n−g} + (next-level reserve) ≤ 7ⁿ -/
theorem dtail_aux : ∀ j n, 5000 * gsum (fun m => 7 ^ m * 4 ^ (n - m)) n (dhi 13 (13 + j)) +
    (if 2 * (13 + j) + 3 ≤ n then
      10000 * (4 * ((13 + j + 1) * (13 + j + 2))) * 4 ^ (2 * (13 + j) + 3) * 7 ^ (n - (2 * (13 + j) + 3))
     else 0) ≤ 7 ^ n
  | 0, n => by
    rw [dhi_le 13 13 (by omega)]
    simp only [gsum, Nat.mul_zero, Nat.zero_add]
    split
    · rename_i hn
      have e7 : 7 ^ n = 7 ^ 29 * 7 ^ (n - 29) := by rw [← Nat.pow_add]; congr 1; omega
      have c : 10000 * (4 * ((13 + 0 + 1) * (13 + 0 + 2))) * 4 ^ (2 * (13 + 0) + 3) ≤ 7 ^ 29 := by
        decide
      have e : n - (2 * (13 + 0) + 3) = n - 29 := rfl
      rw [e, e7]; exact Nat.mul_le_mul_right _ c
    · exact Nat.zero_le _
  | j + 1, n => by
    have ih := dtail_aux j n
    have e1 : 13 + (j + 1) = (13 + j) + 1 := by omega
    rw [e1]
    have hs : dhi 13 (13 + j + 1) = List.replicate (4 * ((13 + j + 1) * (13 + j + 2))) (2 * (13 + j) + 3)
        ++ dhi 13 (13 + j) := by
      show (if 13 < 13 + j + 1 then _ else []) = _
      rw [ite_eq_left (by omega)]
    rw [hs, gsum_append, gsum_replicate]
    generalize hk : 13 + j = k at ih ⊢
    have hk13 : 13 ≤ k := by omega
    by_cases hn : 2 * k + 3 ≤ n
    · have h1 : (1 ≤ 2 * k + 3 ∧ 2 * k + 3 ≤ n) := ⟨by omega, hn⟩
      simp only [h1, and_self, ite_true] at ih ⊢
      have e4 : n - (n - (2 * k + 3)) = 2 * k + 3 := by omega
      rw [e4]
      by_cases hn2 : 2 * (k + 1) + 3 ≤ n
      · simp only [hn2, ite_true]
        have e7 : 7 ^ (n - (2 * k + 3)) = 49 * 7 ^ (n - (2 * (k + 1) + 3)) := by
          rw [show (49 : Nat) = 7 ^ 2 by rfl, ← Nat.pow_add]; congr 1; omega
        have e44 : 4 ^ (2 * (k + 1) + 3) = 16 * 4 ^ (2 * k + 3) := by
          rw [show (16 : Nat) = 4 ^ 2 by rfl, ← Nat.pow_add]; congr 1; omega
        rw [e7] at ih ⊢; rw [e44]
        have hd : 32 * ((k + 1 + 1) * (k + 1 + 2)) ≤ 49 * ((k + 1) * (k + 2)) := by
          have : 32 * (k + 3) ≤ 49 * (k + 1) := by omega
          have := Nat.mul_le_mul_left (k + 2) this
          grind
        generalize 4 ^ (2 * k + 3) = A at ih ⊢
        generalize 7 ^ (n - (2 * (k + 1) + 3)) = B at ih ⊢
        have key : 10000 * (4 * ((k + 1 + 1) * (k + 1 + 2))) * (16 * A) * B
            ≤ 5000 * (4 * ((k + 1) * (k + 2))) * A * (49 * B) := by
          have := Nat.mul_le_mul_right (20000 * A * B) hd
          grind
        grind
      · simp only [hn2, ite_false, Nat.add_zero]
        have : 5000 * (4 * ((k + 1) * (k + 2)) * (7 ^ (n - (2 * k + 3)) * 4 ^ (2 * k + 3)))
            ≤ 10000 * (4 * ((k + 1) * (k + 2))) * 4 ^ (2 * k + 3) * 7 ^ (n - (2 * k + 3)) := by
          grind
        grind
    · have h1 : ¬ (1 ≤ 2 * k + 3 ∧ 2 * k + 3 ≤ n) := by omega
      have hn2 : ¬ (2 * (k + 1) + 3 ≤ n) := by omega
      rw [ite_eq_right h1, ite_eq_right hn2]; rw [ite_eq_right hn] at ih
      omega

theorem dtail (K n : Nat) : 5000 * gsum (fun m => 7 ^ m * 4 ^ (n - m)) n (dhi 13 K) ≤ 7 ^ n := by
  by_cases hK : K ≤ 13
  · rw [dhi_le 13 K hK]; simp [gsum]
  · obtain ⟨j, rfl⟩ : ∃ j, K = 13 + j := ⟨K - 13, by omega⟩
    have := dtail_aux j n; omega

/-- **Uniform bound (Dirac).** For every cut-off K ≥ 13: 4999000·4ⁿ·F(n) ≤ 554385000·7ⁿ. -/
theorem dirac_pow (K : Nat) (hK : 13 ≤ K) (n : Nat) :
    4999000 * 4 ^ n * fockF (diracModes K) n ≤ 554385000 * 7 ^ n := by
  rw [dirac_split 13 K hK]
  induction n using Nat.strongRecOn with
  | _ n ih =>
    have h1 := fockF_le_step_high (dhi 13 K) (diracModes 13) n
    have h2 : 4999000 * 4 ^ n * gsum (fockF (dhi 13 K ++ diracModes 13)) n (dhi 13 K)
        ≤ 554385000 * gsum (fun m => 7 ^ m * 4 ^ (n - m)) n (dhi 13 K) := by
      have hg : ∀ L : List Nat, 4999000 * 4 ^ n * gsum (fockF (dhi 13 K ++ diracModes 13)) n L
          ≤ 554385000 * gsum (fun m => 7 ^ m * 4 ^ (n - m)) n L := by
        intro L
        induction L with
        | nil => simp [gsum]
        | cons g r ihL =>
          simp only [gsum]
          rw [Nat.mul_add, Nat.mul_add]
          apply Nat.add_le_add _ ihL
          by_cases hg : 1 ≤ g ∧ g ≤ n
          · simp only [hg, and_self, ite_true]
            have im := ih (n - g) (by omega)
            have e4 : 4 ^ n = 4 ^ (n - (n - g)) * 4 ^ (n - g) := by
              rw [← Nat.pow_add]; congr 1; omega
            rw [e4]
            have := Nat.mul_le_mul_left (4 ^ (n - (n - g))) im
            grind
          · simp [hg]
      exact hg _
    have h3 := dtail K n
    have h4 := dirac_low n
    have h5 : 4999000 * 4 ^ n * fockF (dhi 13 K ++ diracModes 13) n
        ≤ 4999000 * 4 ^ n * (fockF (diracModes 13) n + gsum (fockF (dhi 13 K ++ diracModes 13)) n (dhi 13 K)) :=
      Nat.mul_le_mul_left _ h1
    have h6 : 4999000 * 4 ^ n * fockF (diracModes 13) n = 4999 * (1000 * fockF (diracModes 13) n * 4 ^ n) := by
      grind
    have h7 := Nat.mul_le_mul_left 110877 h3
    rw [Nat.mul_add, h6] at h5
    omega

theorem dirac_big : ∀ j, 554385000 ^ 3 * 343 ^ (28 + j) ≤ 4999000 ^ 3 * 576 ^ (28 + j)
  | 0 => by decide +kernel
  | j + 1 => by
    have ih := dirac_big j
    have e : 28 + (j + 1) = (28 + j) + 1 := by omega
    rw [e, Nat.pow_succ, Nat.pow_succ]
    have := Nat.mul_le_mul ih (show 343 ≤ 576 by decide)
    rw [Nat.mul_assoc, Nat.mul_assoc] at this; exact this

/-! ### exact values for n < 28: a verified fermionic dynamic programme -/

/-- one fermionic mode of energy f: row'[i] = row[i] + row[i − f] -/
def stepF (f : Nat) (row : List Nat) : List Nat :=
  if f = 0 then row else List.zipWith (· + ·) row (List.replicate f 0 ++ row)

/-- `rowFrom row L` applies the modes of `L` (last one first) to `row` -/
def rowFrom (row : List Nat) : List Nat → List Nat
  | [] => row
  | f :: r => stepF f (rowFrom row r)

/-- `rowF L m = [F(0), …, F(m−1)]` for the fermionic count on `L` -/
def rowF (L : List Nat) (m : Nat) : List Nat := rowFrom (List.replicate m 1) L

theorem rowF_append (m : Nat) : ∀ (A B : List Nat), rowF (A ++ B) m = rowFrom (rowF B m) A
  | [], _ => rfl
  | f :: A, B => by
    show stepF f (rowFrom (List.replicate m 1) (A ++ B)) = stepF f (rowFrom (rowF B m) A)
    rw [← rowF_append m A B]; rfl

theorem stepF_length (f : Nat) (row : List Nat) : (stepF f row).length = row.length := by
  unfold stepF; split
  · rfl
  · simp

theorem getD_replicate_append (f : Nat) (row : List Nat) (i : Nat) :
    (List.replicate f 0 ++ row).getD i 0 = if i < f then 0 else row.getD (i - f) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split
  · rename_i h; simp at h; simp [h]
  · rename_i h; simp at h
    have : ¬ i < f := by omega
    simp [this]

theorem stepF_getD (f : Nat) (row : List Nat) (i : Nat) (hi : i < row.length) :
    (stepF f row).getD i 0 = row.getD i 0 + if 1 ≤ f ∧ f ≤ i then row.getD (i - f) 0 else 0 := by
  unfold stepF
  by_cases hf : f = 0
  · simp [hf]
  · simp only [hf, ite_false]
    have hl : i < (List.replicate f 0 ++ row).length := by simp; omega
    have h1 : (List.zipWith (· + ·) row (List.replicate f 0 ++ row)).getD i 0
        = row.getD i 0 + (List.replicate f 0 ++ row).getD i 0 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_zipWith]
      rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hl]; rfl
    rw [h1, getD_replicate_append]
    by_cases h : i < f
    · have : ¬ (1 ≤ f ∧ f ≤ i) := by omega
      simp [h, this]
    · have : (1 ≤ f ∧ f ≤ i) := by omega
      simp [h, this]

theorem rowFrom_length (row : List Nat) : ∀ L, (rowFrom row L).length = row.length
  | [] => rfl
  | f :: r => by simp only [rowFrom]; rw [stepF_length, rowFrom_length row r]

theorem rowF_correct (m : Nat) : ∀ (L : List Nat) (i : Nat), i < m → (rowF L m).getD i 0 = fockF L i
  | [], i, hi => by
    simp [rowF, rowFrom, fockF, List.getD_eq_getElem?_getD, List.getElem?_replicate, hi]
  | f :: r, i, hi => by
    have hl : i < (rowF r m).length := by simp [rowF, rowFrom_length]; exact hi
    show (stepF f (rowF r m)).getD i 0 = _
    rw [stepF_getD f _ i hl, fockF_cons, rowF_correct m r i hi]
    by_cases h : 1 ≤ f ∧ f ≤ i
    · simp only [h, and_self, ite_true]; rw [rowF_correct m r (i - f) (by omega)]
    · simp [h]

set_option maxRecDepth 100000 in
theorem drow_1 : rowF (diracModes 1) 28 = [1, 1, 1, 9, 9, 9, 37, 37, 37, 93, 93, 93, 163, 163, 163, 219, 219, 219, 247, 247, 247, 255, 255, 255, 256, 256, 256, 256] := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem drow_2 : rowF (diracModes 2) 28 = [1, 1, 1, 9, 9, 33, 61, 61, 253, 309, 585, 1257, 1327, 3535, 4879, 6959, 14687, 16367, 32587, 48043, 60013, 116693, 136013, 221693, 335038, 392998, 690718, 832398] := by
  show rowF (List.replicate 24 5 ++ diracModes 1) 28 = _
  rw [rowF_append, drow_1]; decide +kernel

set_option maxRecDepth 100000 in
theorem drow_3 : rowF (diracModes 3) 28 = [1, 1, 1, 9, 9, 33, 61, 109, 301, 357, 1017, 1689, 2911, 6463, 8935, 20231, 30647, 54599, 103075, 148963, 298501, 436989, 772725, 1292517, 1936198, 3530734, 5064406, 8755558] := by
  show rowF (List.replicate 48 7 ++ diracModes 2) 28 = _
  rw [rowF_append, drow_2]; decide +kernel

set_option maxRecDepth 100000 in
theorem drow_4 : rowF (diracModes 4) 28 = [1, 1, 1, 9, 9, 33, 61, 109, 301, 437, 1097, 1769, 3631, 7183, 11575, 25111, 39367, 78679, 134795, 233483, 436781, 698309, 1318205, 2111597, 3747438, 6326934, 10383486, 18211838] := by
  show rowF (List.replicate 80 9 ++ diracModes 3) 28 = _
  rw [rowF_append, drow_3]; decide +kernel

set_option maxRecDepth 100000 in
theorem drow_5 : rowF (diracModes 5) 28 = [1, 1, 1, 9, 9, 33, 61, 109, 301, 437, 1097, 1889, 3751, 7303, 12655, 26191, 43327, 85999, 147875, 269603, 489221, 829949, 1537625, 2554457, 4616538, 7780194, 13461066, 23171498] := by
  show rowF (List.replicate 120 11 ++ diracModes 4) 28 = _
  rw [rowF_append, drow_4]; decide +kernel

set_option maxRecDepth 100000 in
theorem drow_6 : rowF (diracModes 6) 28 = [1, 1, 1, 9, 9, 33, 61, 109, 301, 437, 1097, 1889, 3751, 7471, 12823, 26359, 44839, 87511, 153419, 279851, 507533, 880517, 1611041, 2738753, 4933890, 8410362, 14701998, 25311566] := by
  show rowF (List.replicate 168 13 ++ diracModes 5) 28 = _
  rw [rowF_append, drow_5]; decide +kernel

set_option maxRecDepth 100000 in
theorem drow_7 : rowF (diracModes 7) 28 = [1, 1, 1, 9, 9, 33, 61, 109, 301, 437, 1097, 1889, 3751, 7471, 12823, 26583, 45063, 87735, 155435, 281867, 514925, 894181, 1635457, 2806177, 5031778, 8656090, 15125134, 26151790] := by
  show rowF (List.replicate 224 15 ++ diracModes 6) 28 = _
  rw [rowF_append, drow_6]; decide +kernel

set_option maxRecDepth 100000 in
theorem drow_8 : rowF (diracModes 8) 28 = [1, 1, 1, 9, 9, 33, 61, 109, 301, 437, 1097, 1889, 3751, 7471, 12823, 26583, 45063, 88023, 155723, 282155, 517517, 896773, 1644961, 2823745, 5063170, 8742778, 15250990, 26467726] := by
  show rowF (List.replicate 288 17 ++ diracModes 7) 28 = _
  rw [rowF_append, drow_7]; decide +kernel

set_option maxRecDepth 100000 in
theorem drow_9 : rowF (diracModes 9) 28 = [1, 1, 1, 9, 9, 33, 61, 109, 301, 437, 1097, 1889, 3751, 7471, 12823, 26583, 45063, 88023, 155723, 282515, 517877, 897133, 1648201, 2826985, 5075050, 8764738, 15290230, 26576086] := by
  show rowF (List.replicate 360 19 ++ diracModes 8) 28 = _
  rw [rowF_append, drow_8]; decide +kernel

set_option maxRecDepth 100000 in
theorem drow_10 : rowF (diracModes 10) 28 = [1, 1, 1, 9, 9, 33, 61, 109, 301, 437, 1097, 1889, 3751, 7471, 12823, 26583, 45063, 88023, 155723, 282515, 517877, 897573, 1648641, 2827425, 5079010, 8768698, 15304750, 26602926] := by
  show rowF (List.replicate 440 21 ++ diracModes 9) 28 = _
  rw [rowF_append, drow_9]; decide +kernel

set_option maxRecDepth 100000 in
theorem drow_11 : rowF (diracModes 11) 28 = [1, 1, 1, 9, 9, 33, 61, 109, 301, 437, 1097, 1889, 3751, 7471, 12823, 26583, 45063, 88023, 155723, 282515, 517877, 897573, 1648641, 2827953, 5079538, 8769226, 15309502, 26607678] := by
  show rowF (List.replicate 528 23 ++ diracModes 10) 28 = _
  rw [rowF_append, drow_10]; decide +kernel

set_option maxRecDepth 100000 in
theorem drow_12 : rowF (diracModes 12) 28 = [1, 1, 1, 9, 9, 33, 61, 109, 301, 437, 1097, 1889, 3751, 7471, 12823, 26583, 45063, 88023, 155723, 282515, 517877, 897573, 1648641, 2827953, 5079538, 8769850, 15310126, 26608302] := by
  show rowF (List.replicate 624 25 ++ diracModes 11) 28 = _
  rw [rowF_append, drow_11]; decide +kernel

set_option maxRecDepth 100000 in
theorem drow_13 : rowF (diracModes 13) 28 = [1, 1, 1, 9, 9, 33, 61, 109, 301, 437, 1097, 1889, 3751, 7471, 12823, 26583, 45063, 88023, 155723, 282515, 517877, 897573, 1648641, 2827953, 5079538, 8769850, 15310126, 26609030] := by
  show rowF (List.replicate 728 27 ++ diracModes 12) 28 = _
  rw [rowF_append, drow_12]; decide +kernel

theorem drow_ok : ∀ n, n < 28 → ([1, 1, 1, 9, 9, 33, 61, 109, 301, 437, 1097, 1889, 3751, 7471, 12823, 26583, 45063, 88023, 155723, 282515, 517877, 897573, 1648641, 2827953, 5079538, 8769850, 15310126, 26609030] : List Nat).getD n 0 ^ 3 ≤ 9 ^ n := by
  decide +kernel

theorem d13_small (n : Nat) (hn : n < 28) : fockF (diracModes 13) n ^ 3 ≤ 9 ^ n := by
  rw [← rowF_correct 28 (diracModes 13) n hn, drow_13]; exact drow_ok n hn

/-- **Sharp Bekenstein-type bound for the Dirac field on S³_R with Pauli exclusion.**  For every
cut-off K and every energy budget n·ħc/(2R), the number F of fermionic Fock states (particles and
antiparticles, occupation 0 or 1) satisfies F³ ≤ 9ⁿ, i.e. ln F ≤ (ln 9 / 3)·n = (2 ln 9 / 3)·E R/(ħc). -/
theorem dirac_sharp (K n : Nat) : fockF (diracModes K) n ^ 3 ≤ 9 ^ n := by
  by_cases hn : n < 28
  · by_cases hK : 13 ≤ K
    · have : fockF (diracModes K) n = fockF (diracModes 13) n := by
        rw [dirac_split 13 K hK]
        exact fockF_append_big _ _ _ (fun g hg => by have := dhi_ge 13 K g hg; omega)
      rw [this]; exact d13_small n hn
    · have h1 : fockF (diracModes K) n ≤ fockF (diracModes 13) n := by
        rw [dirac_split K 13 (by omega)]; exact fockF_le_append _ _ _
      exact Nat.le_trans (Nat.pow_le_pow_left h1 3) (d13_small n hn)
  · obtain ⟨j, rfl⟩ : ∃ j, n = 28 + j := ⟨n - 28, by omega⟩
    have hF : fockF (diracModes K) (28 + j) ≤ fockF (diracModes (max K 13)) (28 + j) := by
      rw [dirac_split K (max K 13) (by omega)]; exact fockF_le_append _ _ _
    have h1 := dirac_pow (max K 13) (by omega) (28 + j)
    have h2 : (4999000 * 4 ^ (28 + j) * fockF (diracModes K) (28 + j)) ^ 3
        ≤ (554385000 * 7 ^ (28 + j)) ^ 3 :=
      Nat.pow_le_pow_left (Nat.le_trans (Nat.mul_le_mul_left _ hF) h1) 3
    rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul,
      Nat.mul_comm (28 + j) 3, Nat.pow_mul, Nat.pow_mul] at h2
    have h3 := dirac_big j
    have e1 : (4 : Nat) ^ 3 = 64 := rfl
    have e2 : (7 : Nat) ^ 3 = 343 := rfl
    rw [e1, e2] at h2
    have e3 : (576 : Nat) ^ (28 + j) = 64 ^ (28 + j) * 9 ^ (28 + j) := by
      rw [← Nat.mul_pow]
    rw [e3] at h3
    have h4 : (4999000 ^ 3 * 64 ^ (28 + j)) * fockF (diracModes K) (28 + j) ^ 3
        ≤ (4999000 ^ 3 * 64 ^ (28 + j)) * 9 ^ (28 + j) := by
      have := Nat.le_trans h2 h3
      grind
    exact Nat.le_of_mul_le_mul_left h4 (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))

/-- The constant is attained: F(3) = 9 (vacuum plus the 8 lowest one-particle states) for every
cut-off K ≥ 1. -/
theorem dirac_three (K : Nat) (hK : 1 ≤ K) : fockF (diracModes K) 3 = 9 := by
  rw [dirac_split 1 K hK, fockF_append_big _ _ _ (fun g hg => by have := dhi_ge 1 K g hg; omega)]
  rw [← rowF_correct 28 (diracModes 1) 3 (by omega), drow_1]; rfl

/-! ### semantics: `fockF` counts the occupation vectors with entries 0 or 1 -/

/-- explicit list of all fermionic occupation vectors (entries 0/1) with energy ≤ n -/
def vecsF : List Nat → Nat → List (List Nat)
  | [], _ => [[]]
  | f :: r, n => (List.range (min 1 (n / f) + 1)).flatMap (fun j => (vecsF r (n - j * f)).map (fun v => j :: v))

theorem nodup_vecsF : ∀ (L : List Nat) n, (vecsF L n).Nodup
  | [], _ => by simp [vecsF]
  | f :: r, n => nodup_flatMap_heads _ (fun j => nodup_vecsF r _) _ List.nodup_range

theorem length_vecsF : ∀ (L : List Nat), (∀ f ∈ L, 1 ≤ f) → ∀ n, (vecsF L n).length = fockF L n
  | [], _, n => by simp [vecsF, fockF]
  | f :: r, h, n => by
    have hf : 1 ≤ f := h f (by simp)
    have hr : ∀ g ∈ r, 1 ≤ g := fun g hg => h g (by simp [hg])
    simp only [vecsF, List.length_flatMap, List.length_map]
    rw [fockF_cons]
    by_cases hn : f ≤ n
    · have h1 : min 1 (n / f) + 1 = 2 := by
        have : 1 ≤ n / f := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
        omega
      rw [h1]
      simp [List.range_succ, length_vecsF r hr, hf, hn]
    · have h1 : min 1 (n / f) + 1 = 1 := by
        have : n / f = 0 := Nat.div_eq_of_lt (by omega)
        omega
      rw [h1]
      have : ¬ (1 ≤ f ∧ f ≤ n) := by omega
      simp [List.range_succ, length_vecsF r hr, this]

theorem mem_vecsF : ∀ (L : List Nat), (∀ f ∈ L, 1 ≤ f) → ∀ n v,
    v ∈ vecsF L n ↔ (v.length = L.length ∧ (∀ x ∈ v, x ≤ 1) ∧ energy L v ≤ n)
  | [], _, n, v => by
    cases v with
    | nil => simp [vecsF, energy]
    | cons j v => simp [vecsF]
  | f :: r, h, n, v => by
    have hf : 1 ≤ f := h f (by simp)
    have hr : ∀ g ∈ r, 1 ≤ g := fun g hg => h g (by simp [hg])
    simp only [vecsF, List.mem_flatMap, List.mem_range, List.mem_map]
    constructor
    · rintro ⟨j, hj, w, hw, rfl⟩
      have := (mem_vecsF r hr _ w).1 hw
      have hj1 : j ≤ 1 := by omega
      have hjf : j * f ≤ n := by
        have h2 : j ≤ n / f := by omega
        have := Nat.mul_le_mul_right f h2
        exact Nat.le_trans this (Nat.div_mul_le_self n f)
      simp only [List.length_cons, energy, List.mem_cons, forall_eq_or_imp]
      exact ⟨by omega, ⟨hj1, this.2.1⟩, by omega⟩
    · intro hv
      cases v with
      | nil => simp at hv
      | cons j w =>
        simp only [List.length_cons, energy, List.mem_cons, forall_eq_or_imp] at hv
        obtain ⟨hl, ⟨hj1, hw1⟩, he⟩ := hv
        have hjf : j * f ≤ n := by omega
        refine ⟨j, ?_, w, (mem_vecsF r hr _ w).2 ⟨by omega, hw1, by omega⟩, rfl⟩
        have : j ≤ n / f := (Nat.le_div_iff_mul_le (by omega)).2 hjf
        omega

/-- Dirac field with Pauli exclusion, end to end: the fermionic Fock states with energy
≤ n ħc/(2R) are exactly the listed 0/1 occupation vectors; their number F obeys F³ ≤ 9ⁿ for every
cut-off, with equality at n = 3. -/
theorem dirac_end_to_end (K n : Nat) :
    (vecsF (diracModes K) n).Nodup ∧
    (∀ v, v ∈ vecsF (diracModes K) n ↔
      v.length = (diracModes K).length ∧ (∀ x ∈ v, x ≤ 1) ∧ energy (diracModes K) v ≤ n) ∧
    (vecsF (diracModes K) n).length ^ 3 ≤ 9 ^ n ∧
    (1 ≤ K → (vecsF (diracModes K) 3).length = 9) := by
  refine ⟨nodup_vecsF _ _, mem_vecsF _ (dirac_pos K) n, ?_, fun h => ?_⟩
  · rw [length_vecsF _ (dirac_pos K)]; exact dirac_sharp K n
  · rw [length_vecsF _ (dirac_pos K)]; exact dirac_three K h

/-! ## Part XII. Free QED on S³: photons and electrons together, F⁸ ≤ 422ⁿ, attained at n = 8

Units ħc/(2R).  A state of a mixed system is a bosonic occupation vector on the photon modes
together with a fermionic (0/1) occupation vector on the Dirac modes.  `fockQ B b n` counts the
bosonic part on the list `B` over an arbitrary "base" count `b` (here the fermionic count). -/

/-- bosonic modes `B` over the base count `b` -/
def fockQ : List Nat → (Nat → Nat) → Nat → Nat
  | [], b, n => b n
  | f :: r, b, n => fockQ r b n + if _h : 1 ≤ f ∧ f ≤ n then fockQ (f :: r) b (n - f) else 0
termination_by L _ n => (L.length, n)
decreasing_by
  · exact Prod.Lex.left _ _ (by simp)
  · exact Prod.Lex.right _ (by omega)

theorem fockQ_nil (b : Nat → Nat) (n : Nat) : fockQ [] b n = b n := by rw [fockQ]

theorem fockQ_cons (f : Nat) (r : List Nat) (b : Nat → Nat) (n : Nat) :
    fockQ (f :: r) b n = fockQ r b n + if 1 ≤ f ∧ f ≤ n then fockQ (f :: r) b (n - f) else 0 := by
  rw [fockQ]; simp

theorem fockQ_le_cons (f : Nat) (r : List Nat) (b : Nat → Nat) (n : Nat) :
    fockQ r b n ≤ fockQ (f :: r) b n := by
  rw [fockQ_cons f r b n]; omega

theorem fockQ_le_append (b : Nat → Nat) : ∀ (h L : List Nat) (n : Nat), fockQ L b n ≤ fockQ (h ++ L) b n
  | [], _, _ => Nat.le_refl _
  | f :: h, L, n => Nat.le_trans (fockQ_le_append b h L n) (fockQ_le_cons f (h ++ L) b n)

theorem fockQ_append_big (b : Nat → Nat) : ∀ (h L : List Nat) (n : Nat), (∀ g ∈ h, n < g) →
    fockQ (h ++ L) b n = fockQ L b n
  | [], _, _, _ => rfl
  | f :: h, L, n, H => by
    show fockQ (f :: (h ++ L)) b n = _
    rw [fockQ_cons]
    have hf : ¬ (1 ≤ f ∧ f ≤ n) := by have := H f (by simp); omega
    simp only [hf, ite_false, Nat.add_zero]
    exact fockQ_append_big b h L n (fun g hg => H g (by simp [hg]))

/-- monotonicity in the base count -/
theorem fockQ_mono_base {b b' : Nat → Nat} : ∀ (L : List Nat) (n : Nat),
    (∀ m, m ≤ n → b m ≤ b' m) → fockQ L b n ≤ fockQ L b' n
  | [], n, H => by rw [fockQ_nil, fockQ_nil]; exact H n (Nat.le_refl n)
  | f :: r, n, H => by
    induction n using Nat.strongRecOn with
    | _ n ih =>
      rw [fockQ_cons f r b n, fockQ_cons f r b' n]
      have h1 := fockQ_mono_base r n H
      by_cases hf : 1 ≤ f ∧ f ≤ n
      · simp only [hf, and_self, ite_true]
        have h2 := ih (n - f) (by omega) (fun m hm => H m (by omega))
        omega
      · simp only [hf, ite_false, Nat.add_zero]; exact h1

theorem fockQ_congr_base {b b' : Nat → Nat} (L : List Nat) (n : Nat)
    (H : ∀ m, m ≤ n → b m = b' m) : fockQ L b n = fockQ L b' n :=
  Nat.le_antisymm (fockQ_mono_base L n (fun m hm => Nat.le_of_eq (H m hm)))
    (fockQ_mono_base L n (fun m hm => Nat.le_of_eq (H m hm).symm))

/-- peeling high bosonic modes -/
theorem fockQ_peelB (b : Nat → Nat) : ∀ (h L : List Nat) (n : Nat),
    fockQ (h ++ L) b n ≤ fockQ L b n + gsum (fockQ (h ++ L) b) n h
  | [], L, n => by simp [gsum]
  | f :: h, L, n => by
    have ih := fockQ_peelB b h L n
    have hm : gsum (fockQ (h ++ L) b) n h ≤ gsum (fockQ (f :: (h ++ L)) b) n h :=
      gsum_mono (fun m _ => fockQ_le_cons f (h ++ L) b m) h
    show fockQ (f :: (h ++ L)) b n ≤ _
    rw [fockQ_cons]; simp only [List.cons_append, gsum]
    by_cases hf : 1 ≤ f ∧ f ≤ n
    · simp only [hf, and_self, ite_true]
      have := fockQ_le_cons f (h ++ L) b (n - f)
      omega
    · simp only [hf, ite_false, Nat.add_zero]; omega

/-- termwise lemma for peeling fermionic modes under a bosonic mode -/
theorem gsum_shift_le (f : Nat) (r : List Nat) (b' : Nat → Nat) (n : Nat) : ∀ h : List Nat,
    gsum (fockQ r b') n h + (if 1 ≤ f ∧ f ≤ n then gsum (fockQ (f :: r) b') (n - f) h else 0)
      ≤ gsum (fockQ (f :: r) b') n h
  | [] => by simp [gsum]
  | g :: t => by
    have ih := gsum_shift_le f r b' n t
    simp only [gsum]
    by_cases hf : 1 ≤ f ∧ f ≤ n
    · simp only [hf, and_self, ite_true] at ih ⊢
      by_cases hg : 1 ≤ g ∧ g ≤ n
      · simp only [hg, and_self, ite_true]
        rw [fockQ_cons f r b' (n - g)]
        by_cases hfg : 1 ≤ g ∧ g ≤ n - f
        · have hfg' : 1 ≤ f ∧ f ≤ n - g := by omega
          simp only [hfg, hfg', and_self, ite_true]
          have e : n - f - g = n - g - f := by omega
          rw [e]; omega
        · have hfg2 : ¬ (1 ≤ f ∧ f ≤ n - g) := by omega
          have hfg3 : ¬ (g ≤ n - f) := by omega
          (try simp only [hfg, hfg2, hfg3, and_false, ite_false]); omega
      · have hfg : ¬ (1 ≤ g ∧ g ≤ n - f) := by omega
        simp only [hg, hfg, ite_false]; omega
    · simp only [hf, ite_false, Nat.add_zero] at ih ⊢
      by_cases hg : 1 ≤ g ∧ g ≤ n
      · simp only [hg, and_self, ite_true]
        have := fockQ_le_cons f r b' (n - g)
        omega
      · simp only [hg, ite_false]; omega

/-- peeling high fermionic modes through the bosonic list -/
theorem fockQ_peelF {b b' : Nat → Nat} (h : List Nat)
    (Hb : ∀ n, b' n ≤ b n + gsum b' n h) : ∀ (L : List Nat) (n : Nat),
    fockQ L b' n ≤ fockQ L b n + gsum (fockQ L b') n h
  | [], n => by
    rw [fockQ_nil, fockQ_nil]
    have : gsum (fockQ [] b') n h = gsum b' n h := by
      have : fockQ [] b' = b' := by funext m; exact fockQ_nil b' m
      rw [this]
    rw [this]; exact Hb n
  | f :: r, n => by
    induction n using Nat.strongRecOn with
    | _ n ih =>
      rw [fockQ_cons f r b' n, fockQ_cons f r b n]
      have h1 := fockQ_peelF h Hb r n
      have h3 := gsum_shift_le f r b' n h
      by_cases hf : 1 ≤ f ∧ f ≤ n
      · simp only [hf, and_self, ite_true] at h3 ⊢
        have h2 := ih (n - f) (by omega)
        omega
      · simp only [hf, ite_false, Nat.add_zero] at h3 ⊢
        omega

/-! ### product bound for the mixed system at ratio 4/7 -/

def prodBP : List Nat → Nat
  | [] => 1
  | f :: r => 7 ^ f * prodBP r

def prodBD : List Nat → Nat
  | [] => 1
  | f :: r => (7 ^ f - 4 ^ f) * prodBD r

theorem fockQ_prod_bound (b : Nat → Nat) (Q S : Nat) (Hb : ∀ n, b n * Q * 4 ^ n ≤ S * 7 ^ n) :
    ∀ (L : List Nat) (n : Nat), fockQ L b n * prodBD L * Q * 4 ^ n ≤ prodBP L * S * 7 ^ n
  | [], n => by rw [fockQ_nil]; simp only [prodBD, prodBP, Nat.mul_one, Nat.one_mul]; exact Hb n
  | f :: r, n => by
    induction n using Nat.strongRecOn with
    | _ n ihn =>
      have ihr := fockQ_prod_bound b Q S Hb r n
      have h47 : 4 ^ f ≤ 7 ^ f := Nat.pow_le_pow_left (by decide) f
      have hsub : (7 ^ f - 4 ^ f) + 4 ^ f = 7 ^ f := Nat.sub_add_cancel h47
      rw [fockQ_cons]; simp only [prodBD, prodBP]
      have a1 : fockQ r b n * ((7 ^ f - 4 ^ f) * prodBD r) * Q * 4 ^ n
          = (7 ^ f - 4 ^ f) * (fockQ r b n * prodBD r * Q * 4 ^ n) := by grind
      have b1 := Nat.mul_le_mul_left (7 ^ f - 4 ^ f) ihr
      by_cases hf : 1 ≤ f ∧ f ≤ n
      · simp only [hf, and_self, ite_true]
        have h2 := ihn (n - f) (by omega)
        simp only [prodBD, prodBP] at h2
        have e4 : 4 ^ n = 4 ^ f * 4 ^ (n - f) := by rw [← Nat.pow_add]; congr 1; omega
        have e7 : 7 ^ n = 7 ^ f * 7 ^ (n - f) := by rw [← Nat.pow_add]; congr 1; omega
        have a2 : fockQ (f :: r) b (n - f) * ((7 ^ f - 4 ^ f) * prodBD r) * Q * 4 ^ n
            = 4 ^ f * (fockQ (f :: r) b (n - f) * ((7 ^ f - 4 ^ f) * prodBD r) * Q * 4 ^ (n - f)) := by
          rw [e4]; grind
        have b2 := Nat.mul_le_mul_left (4 ^ f) h2
        have c1 : (7 ^ f - 4 ^ f) * (prodBP r * S * 7 ^ n) + 4 ^ f * (7 ^ f * prodBP r * S * 7 ^ (n - f))
            = 7 ^ f * prodBP r * S * 7 ^ n := by
          have : 4 ^ f * (7 ^ f * prodBP r * S * 7 ^ (n - f)) = 4 ^ f * (prodBP r * S * 7 ^ n) := by
            rw [e7]; grind
          rw [this, ← Nat.add_mul, hsub]; grind
        rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, a1, a2]; omega
      · simp only [hf, ite_false, Nat.add_zero]
        rw [a1]
        calc (7 ^ f - 4 ^ f) * (fockQ r b n * prodBD r * Q * 4 ^ n)
            ≤ (7 ^ f - 4 ^ f) * (prodBP r * S * 7 ^ n) := b1
          _ ≤ 7 ^ f * (prodBP r * S * 7 ^ n) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
          _ = 7 ^ f * prodBP r * S * 7 ^ n := by grind

/-! ### the dynamic programme over a base row -/

theorem compRowFrom_append (row : List Nat) : ∀ (A B : List Nat),
    compRowFrom row (A ++ B) = compRowFrom (compRowFrom row B) A
  | [], _ => rfl
  | f :: A, B => by
    simp only [List.cons_append, compRowFrom]; rw [compRowFrom_append row A B]

theorem compRowFrom_correct (b : Nat → Nat) (m : Nat) : ∀ (L : List Nat),
    compRowFrom (rp b m) L = rp (fockQ L b) m
  | [] => by
    simp only [compRowFrom]; congr; funext i; rw [fockQ_nil]
  | f :: r => by
    simp only [compRowFrom]
    rw [compRowFrom_correct b m r, rp_reverse]
    have := go_correct f (fockQ r b) (fockQ (f :: r) b) (fun i => by rw [fockQ_cons]) m 0
    simp only [rp, Nat.zero_add] at this; exact this

theorem rowF_reverse (L : List Nat) (m : Nat) : (rowF L m).reverse = rp (fockF L) m := by
  apply List.ext_getElem
  · simp [rowF, rowFrom_length, rp_length]
  · intro j h1 h2
    have hl : (rowF L m).length = m := by simp [rowF, rowFrom_length]
    rw [List.getElem_reverse]
    have e1 := rowF_correct m L ((rowF L m).length - 1 - j) (by rw [List.length_reverse, hl] at h1; rw [hl]; omega)
    have e2 := rp_getD (fockF L) m j (by simp [rp_length] at h2; exact h2)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp only [List.length_reverse] at h1; omega)] at e1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2] at e2
    simp only [Option.getD_some] at e1 e2
    rw [e1, e2, hl]

/-! ### the photon modes in units ħc/(2R) -/

/-- photon levels k = 1..N in units ħc/(2R): energy 2k, 2(k−1)(k+1) = 2(k² − 1) modes -/
def qedPhot : Nat → List Nat
  | 0 => []
  | N + 1 => List.replicate (2 * (N * (N + 2))) (2 * (N + 1)) ++ qedPhot N

/-- the same photon list as `maxwellModes`, with every energy doubled (unit change) -/
theorem qedPhot_eq_maxwell : ∀ N, qedPhot N = (maxwellModes N).map (2 * ·)
  | 0 => rfl
  | N + 1 => by
    simp only [qedPhot, maxwellModes, List.map_append, List.map_replicate]
    rw [qedPhot_eq_maxwell N]
    have : 2 * ((N + 1) * (N + 1) - 1) = 2 * (N * (N + 2)) := by
      have : (N + 1) * (N + 1) = N * (N + 2) + 1 := by grind
      omega
    rw [this]

/-- photon levels M < k ≤ N -/
def phi (M : Nat) : Nat → List Nat
  | 0 => []
  | N + 1 => if M < N + 1 then List.replicate (2 * (N * (N + 2))) (2 * (N + 1)) ++ phi M N else []

theorem phot_split (M : Nat) : ∀ N, M ≤ N → qedPhot N = phi M N ++ qedPhot M
  | 0, h => by have : M = 0 := by omega
               subst this; rfl
  | N + 1, h => by
    by_cases hM : M = N + 1
    · subst hM; simp [phi]
    · have : M < N + 1 := by omega
      simp only [qedPhot, phi, this, ite_true, List.append_assoc]
      rw [phot_split M N (by omega)]

theorem phi_ge (M : Nat) : ∀ N, ∀ g ∈ phi M N, 2 * (M + 1) ≤ g
  | 0 => by simp [phi]
  | N + 1 => by
    intro g hg
    unfold phi at hg
    by_cases h : M < N + 1
    · simp only [h, ite_true, List.mem_append] at hg
      rcases hg with hg | hg
      · rw [List.eq_of_mem_replicate hg]; omega
      · exact phi_ge M N g hg
    · simp [h] at hg

theorem phi_le (M : Nat) : ∀ N, N ≤ M → phi M N = []
  | 0, _ => rfl
  | N + 1, h => by simp [phi]; omega

/-- photon tail potential for levels k ≥ 17 -/
theorem ptail_aux : ∀ j n, 5000 * gsum (fun m => 7 ^ m * 4 ^ (n - m)) n (phi 16 (16 + j)) +
    (if 2 * (16 + j + 1) ≤ n then
      10000 * (2 * ((16 + j) * (16 + j + 2))) * 4 ^ (2 * (16 + j + 1)) * 7 ^ (n - 2 * (16 + j + 1))
     else 0) ≤ 7 ^ n
  | 0, n => by
    rw [phi_le 16 16 (by omega)]
    simp only [gsum, Nat.mul_zero, Nat.zero_add]
    split
    · rename_i hn
      have e7 : 7 ^ n = 7 ^ 34 * 7 ^ (n - 34) := by rw [← Nat.pow_add]; congr 1; omega
      have c : 10000 * (2 * ((16 + 0) * (16 + 0 + 2))) * 4 ^ (2 * (16 + 0 + 1)) ≤ 7 ^ 34 := by
        decide
      have e : n - 2 * (16 + 0 + 1) = n - 34 := rfl
      rw [e, e7]; exact Nat.mul_le_mul_right _ c
    · exact Nat.zero_le _
  | j + 1, n => by
    have ih := ptail_aux j n
    have e1 : 16 + (j + 1) = (16 + j) + 1 := by omega
    rw [e1]
    have hs : phi 16 (16 + j + 1) = List.replicate (2 * ((16 + j) * (16 + j + 2))) (2 * (16 + j + 1))
        ++ phi 16 (16 + j) := by
      show (if 16 < 16 + j + 1 then _ else []) = _
      rw [ite_eq_left (by omega)]
    rw [hs, gsum_append, gsum_replicate]
    generalize hk : 16 + j = k at ih ⊢
    have hk16 : 16 ≤ k := by omega
    by_cases hn : 2 * (k + 1) ≤ n
    · have h1 : (1 ≤ 2 * (k + 1) ∧ 2 * (k + 1) ≤ n) := ⟨by omega, hn⟩
      simp only [h1, and_self, ite_true] at ih ⊢
      have e4 : n - (n - 2 * (k + 1)) = 2 * (k + 1) := by omega
      rw [e4]
      by_cases hn2 : 2 * (k + 1 + 1) ≤ n
      · simp only [hn2, ite_true]
        have e7 : 7 ^ (n - 2 * (k + 1)) = 49 * 7 ^ (n - 2 * (k + 1 + 1)) := by
          rw [show (49 : Nat) = 7 ^ 2 by rfl, ← Nat.pow_add]; congr 1; omega
        have e44 : 4 ^ (2 * (k + 1 + 1)) = 16 * 4 ^ (2 * (k + 1)) := by
          rw [show (16 : Nat) = 4 ^ 2 by rfl, ← Nat.pow_add]; congr 1; omega
        rw [e7] at ih ⊢; rw [e44]
        have hd : 32 * ((k + 1) * (k + 1 + 2)) ≤ 49 * (k * (k + 2)) := by
          have : 32 * ((k + 1) * (k + 3)) ≤ 49 * (k * (k + 2)) := by
            obtain ⟨t, rfl⟩ : ∃ t, k = t + 16 := ⟨k - 16, by omega⟩
            grind
          grind
        generalize 4 ^ (2 * (k + 1)) = A at ih ⊢
        generalize 7 ^ (n - 2 * (k + 1 + 1)) = B at ih ⊢
        have key : 10000 * (2 * ((k + 1) * (k + 1 + 2))) * (16 * A) * B
            ≤ 5000 * (2 * (k * (k + 2))) * A * (49 * B) := by
          have := Nat.mul_le_mul_right (10000 * A * B) hd
          grind
        grind
      · simp only [hn2, ite_false, Nat.add_zero]
        have : 5000 * (2 * (k * (k + 2)) * (7 ^ (n - 2 * (k + 1)) * 4 ^ (2 * (k + 1))))
            ≤ 10000 * (2 * (k * (k + 2))) * 4 ^ (2 * (k + 1)) * 7 ^ (n - 2 * (k + 1)) := by
          grind
        grind
    · have h1 : ¬ (1 ≤ 2 * (k + 1) ∧ 2 * (k + 1) ≤ n) := by omega
      have hn2 : ¬ (2 * (k + 1 + 1) ≤ n) := by omega
      rw [ite_eq_right h1, ite_eq_right hn2]; rw [ite_eq_right hn] at ih
      omega

theorem ptail (N n : Nat) : 5000 * gsum (fun m => 7 ^ m * 4 ^ (n - m)) n (phi 16 N) ≤ 7 ^ n := by
  by_cases hN : N ≤ 16
  · rw [phi_le 16 N hN]; simp [gsum]
  · obtain ⟨j, rfl⟩ : ∃ j, N = 16 + j := ⟨N - 16, by omega⟩
    have := ptail_aux j n; omega

theorem dhi_split2 : ∀ K, 16 ≤ K → dhi 13 K = dhi 16 K ++ dhi 13 16
  | 0, h => by omega
  | K + 1, h => by
    by_cases hK : K + 1 = 16
    · rw [hK, dhi_le 16 16 (Nat.le_refl _)]; rfl
    · have h13 : 13 < K + 1 := by omega
      have h16 : 16 < K + 1 := by omega
      have e1 : dhi 13 (K + 1) = List.replicate (4 * ((K + 1) * (K + 2))) (2 * K + 3) ++ dhi 13 K := by
        show (if 13 < K + 1 then _ else []) = _
        rw [ite_eq_left h13]
      have e2 : dhi 16 (K + 1) = List.replicate (4 * ((K + 1) * (K + 2))) (2 * K + 3) ++ dhi 16 K := by
        show (if 16 < K + 1 then _ else []) = _
        rw [ite_eq_left h16]
      rw [e1, e2, dhi_split2 K (by omega), List.append_assoc]

theorem dtail16 (K n : Nat) : 5000 * gsum (fun m => 7 ^ m * 4 ^ (n - m)) n (dhi 16 K) ≤ 7 ^ n := by
  by_cases hK : K ≤ 16
  · rw [dhi_le 16 K hK]; simp [gsum]
  · have h := dtail K n
    rw [dhi_split2 K (by omega), gsum_append] at h
    rw [Nat.mul_add] at h; omega

/-! ### the uniform bound for free QED -/

set_option maxRecDepth 100000 in
/-- Π_{k ≤ 16} (1 − (4/7)^{2k})^{−2(k²−1)} · Π_{k ≤ 15} (1 + (4/7)^{2k+3})^{4(k+1)(k+2)} ≤ 752.890 -/
theorem qlow_const : 1000 * (prodBP (qedPhot 16) * prodS (diracModes 16))
    ≤ 752890 * (prodBD (qedPhot 16) * prodQ (diracModes 16)) := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem qlow_pos : 0 < prodBD (qedPhot 16) * prodQ (diracModes 16) := by decide +kernel

theorem qed_low (n : Nat) :
    1000 * fockQ (qedPhot 16) (fockF (diracModes 16)) n * 4 ^ n ≤ 752890 * 7 ^ n := by
  have h := fockQ_prod_bound (fockF (diracModes 16)) (prodQ (diracModes 16)) (prodS (diracModes 16))
    (fockF_prod_bound (diracModes 16)) (qedPhot 16) n
  have hc := qlow_const
  have hD := qlow_pos
  generalize fockQ (qedPhot 16) (fockF (diracModes 16)) n = F at h ⊢
  generalize prodBD (qedPhot 16) = a at h hc hD
  generalize prodQ (diracModes 16) = b at h hc hD
  generalize prodBP (qedPhot 16) = c at h hc
  generalize prodS (diracModes 16) = d at h hc
  have : (1000 * F * 4 ^ n) * (a * b) ≤ (752890 * 7 ^ n) * (a * b) := by
    calc (1000 * F * 4 ^ n) * (a * b) = 1000 * (F * a * b * 4 ^ n) := by grind
      _ ≤ 1000 * (c * d * 7 ^ n) := Nat.mul_le_mul_left _ h
      _ = (1000 * (c * d)) * 7 ^ n := by grind
      _ ≤ (752890 * (a * b)) * 7 ^ n := Nat.mul_le_mul_right _ hc
      _ = (752890 * 7 ^ n) * (a * b) := by grind
  exact Nat.le_of_mul_le_mul_right this hD

/-- **Uniform bound (free QED).** For all cut-offs N, K ≥ 16:
2498000·4ⁿ·F(n) ≤ 1882225000·7ⁿ. -/
theorem qed_pow (N K : Nat) (hN : 16 ≤ N) (hK : 16 ≤ K) (n : Nat) :
    2498000 * 4 ^ n * fockQ (qedPhot N) (fockF (diracModes K)) n ≤ 1882225000 * 7 ^ n := by
  rw [phot_split 16 N hN, dirac_split 16 K hK]
  induction n using Nat.strongRecOn with
  | _ n ih =>
    have hg : ∀ L : List Nat,
        2498000 * 4 ^ n * gsum (fockQ (phi 16 N ++ qedPhot 16) (fockF (dhi 16 K ++ diracModes 16))) n L
          ≤ 1882225000 * gsum (fun m => 7 ^ m * 4 ^ (n - m)) n L := by
      intro L
      induction L with
      | nil => simp [gsum]
      | cons g r ihL =>
        simp only [gsum]
        rw [Nat.mul_add, Nat.mul_add]
        apply Nat.add_le_add _ ihL
        by_cases hg : 1 ≤ g ∧ g ≤ n
        · simp only [hg, and_self, ite_true]
          have im := ih (n - g) (by omega)
          have e4 : 4 ^ n = 4 ^ (n - (n - g)) * 4 ^ (n - g) := by
            rw [← Nat.pow_add]; congr 1; omega
          rw [e4]
          have := Nat.mul_le_mul_left (4 ^ (n - (n - g))) im
          grind
        · simp [hg]
    have h1 := fockQ_peelB (fockF (dhi 16 K ++ diracModes 16)) (phi 16 N) (qedPhot 16) n
    have h2 := fockQ_peelF (b := fockF (diracModes 16)) (b' := fockF (dhi 16 K ++ diracModes 16))
      (dhi 16 K) (fun m => fockF_le_step_high (dhi 16 K) (diracModes 16) m) (qedPhot 16) n
    have h3 : gsum (fockQ (qedPhot 16) (fockF (dhi 16 K ++ diracModes 16))) n (dhi 16 K)
        ≤ gsum (fockQ (phi 16 N ++ qedPhot 16) (fockF (dhi 16 K ++ diracModes 16))) n (dhi 16 K) :=
      gsum_mono (fun m _ => fockQ_le_append _ _ _ m) _
    have h4 := hg (phi 16 N)
    have h5 := hg (dhi 16 K)
    have h6 := ptail N n
    have h7 := dtail16 K n
    have h8 := qed_low n
    generalize fockQ (phi 16 N ++ qedPhot 16) (fockF (dhi 16 K ++ diracModes 16)) n = G at h1 ⊢
    generalize fockQ (qedPhot 16) (fockF (dhi 16 K ++ diracModes 16)) n = G1 at h1 h2
    generalize fockQ (qedPhot 16) (fockF (diracModes 16)) n = G0 at h2 h8
    generalize gsum (fockQ (phi 16 N ++ qedPhot 16) (fockF (dhi 16 K ++ diracModes 16))) n (phi 16 N) = SB at h1 h4
    generalize gsum (fockQ (phi 16 N ++ qedPhot 16) (fockF (dhi 16 K ++ diracModes 16))) n (dhi 16 K) = SF at h3 h5
    generalize gsum (fockQ (qedPhot 16) (fockF (dhi 16 K ++ diracModes 16))) n (dhi 16 K) = SF1 at h2 h3
    generalize gsum (fun m => 7 ^ m * 4 ^ (n - m)) n (phi 16 N) = TB at h4 h6
    generalize gsum (fun m => 7 ^ m * 4 ^ (n - m)) n (dhi 16 K) = TF at h5 h7
    generalize 4 ^ n = P at h4 h5 h8 ⊢
    generalize 7 ^ n = Z at h6 h7 h8 ⊢
    have hG : G ≤ G0 + SF + SB := by omega
    have k1 : 2498000 * P * G ≤ 2498000 * P * (G0 + SF + SB) := Nat.mul_le_mul_left _ hG
    have k2 : 2498000 * P * (G0 + SF + SB) = 2498 * (1000 * G0 * P) + 2498000 * P * SF + 2498000 * P * SB := by
      grind
    have k3 := Nat.mul_le_mul_left 2498 h8
    have k4 := Nat.mul_le_mul_left 376445 h6
    have k5 := Nat.mul_le_mul_left 376445 h7
    omega

theorem qed_big : ∀ j, 1882225000 ^ 8 * 5764801 ^ (34 + j) ≤ 2498000 ^ 8 * 27656192 ^ (34 + j)
  | 0 => by decide +kernel
  | j + 1 => by
    have ih := qed_big j
    have e : 34 + (j + 1) = (34 + j) + 1 := by omega
    rw [e, Nat.pow_succ, Nat.pow_succ]
    have := Nat.mul_le_mul ih (show 5764801 ≤ 27656192 by decide)
    rw [Nat.mul_assoc, Nat.mul_assoc] at this; exact this

set_option maxRecDepth 100000 in
theorem qd_1 : rowF (diracModes 1) 34 = [1, 1, 1, 9, 9, 9, 37, 37, 37, 93, 93, 93, 163, 163, 163, 219, 219, 219, 247, 247, 247, 255, 255, 255, 256, 256, 256, 256, 256, 256, 256, 256, 256, 256] := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem qd_2 : rowF (diracModes 2) 34 = [1, 1, 1, 9, 9, 33, 61, 61, 253, 309, 585, 1257, 1327, 3535, 4879, 6959, 14687, 16367, 32587, 48043, 60013, 116693, 136013, 221693, 335038, 392998, 690718, 832398, 1180158, 1775238, 2023178, 3215498, 3959318, 5092758] := by
  show rowF (List.replicate 24 5 ++ diracModes 1) 34 = _
  rw [rowF_append, qd_1]; decide +kernel

set_option maxRecDepth 100000 in
theorem qd_3 : rowF (diracModes 3) 34 = [1, 1, 1, 9, 9, 33, 61, 109, 301, 357, 1017, 1689, 2911, 6463, 8935, 20231, 30647, 54599, 103075, 148963, 298501, 436989, 772725, 1292517, 1936198, 3530734, 5064406, 8755558, 13534570, 20724082, 34770422, 49628678, 83073650, 121812658] := by
  show rowF (List.replicate 48 7 ++ diracModes 2) 34 = _
  rw [rowF_append, qd_2]; decide +kernel

set_option maxRecDepth 100000 in
theorem qd_4 : rowF (diracModes 4) 34 = [1, 1, 1, 9, 9, 33, 61, 109, 301, 437, 1097, 1769, 3631, 7183, 11575, 25111, 39367, 78679, 134795, 233483, 436781, 698309, 1318205, 2111597, 3747438, 6326934, 10383486, 18211838, 28747490, 50023562, 79667742, 132609198, 217420890, 345650218] := by
  show rowF (List.replicate 80 9 ++ diracModes 3) 34 = _
  rw [rowF_append, qd_3]; decide +kernel

set_option maxRecDepth 100000 in
theorem qd_5 : rowF (diracModes 5) 34 = [1, 1, 1, 9, 9, 33, 61, 109, 301, 437, 1097, 1889, 3751, 7303, 12655, 26191, 43327, 85999, 147875, 269603, 489221, 829949, 1537625, 2554457, 4616538, 7780194, 13461066, 23171498, 38624510, 66977222, 109834842, 188143098, 309050550, 516746318] := by
  show rowF (List.replicate 120 11 ++ diracModes 4) 34 = _
  rw [rowF_append, qd_4]; decide +kernel

set_option maxRecDepth 100000 in
theorem qd_6 : rowF (diracModes 6) 34 = [1, 1, 1, 9, 9, 33, 61, 109, 301, 437, 1097, 1889, 3751, 7471, 12823, 26359, 44839, 87511, 153419, 279851, 507533, 880517, 1611041, 2738753, 4933890, 8410362, 14701998, 25311566, 43038626, 74382410, 124408926, 213449022, 355199562, 600464498] := by
  show rowF (List.replicate 168 13 ++ diracModes 5) 34 = _
  rw [rowF_append, qd_5]; decide +kernel

set_option maxRecDepth 100000 in
theorem qd_7 : rowF (diracModes 7) 34 = [1, 1, 1, 9, 9, 33, 61, 109, 301, 437, 1097, 1889, 3751, 7471, 12823, 26583, 45063, 87735, 155435, 281867, 514925, 894181, 1635457, 2806177, 5031778, 8656090, 15125134, 26151790, 44712130, 77254762, 130338318, 223517934, 374827002, 635055138] := by
  show rowF (List.replicate 224 15 ++ diracModes 6) 34 = _
  rw [rowF_append, qd_6]; decide +kernel

set_option maxRecDepth 100000 in
theorem qd_8 : rowF (diracModes 8) 34 = [1, 1, 1, 9, 9, 33, 61, 109, 301, 437, 1097, 1889, 3751, 7471, 12823, 26583, 45063, 88023, 155723, 282155, 517517, 896773, 1644961, 2823745, 5063170, 8742778, 15250990, 26467726, 45256162, 78335050, 132489966, 227210958, 382482906, 648033282] := by
  show rowF (List.replicate 288 17 ++ diracModes 7) 34 = _
  rw [rowF_append, qd_7]; decide +kernel

set_option maxRecDepth 100000 in
theorem qd_9 : rowF (diracModes 9) 34 = [1, 1, 1, 9, 9, 33, 61, 109, 301, 437, 1097, 1889, 3751, 7471, 12823, 26583, 45063, 88023, 155723, 282515, 517877, 897133, 1648201, 2826985, 5075050, 8764738, 15290230, 26576086, 45413482, 78729970, 133170006, 228561318, 385172466, 652649562] := by
  show rowF (List.replicate 360 19 ++ diracModes 8) 34 = _
  rw [rowF_append, qd_8]; decide +kernel

set_option maxRecDepth 100000 in
theorem qd_10 : rowF (diracModes 10) 34 = [1, 1, 1, 9, 9, 33, 61, 109, 301, 437, 1097, 1889, 3751, 7471, 12823, 26583, 45063, 88023, 155723, 282515, 517877, 897573, 1648641, 2827425, 5079010, 8768698, 15304750, 26602926, 45461442, 78862410, 133362286, 229043998, 386003626, 654300002] := by
  show rowF (List.replicate 440 21 ++ diracModes 9) 34 = _
  rw [rowF_append, qd_9]; decide +kernel

set_option maxRecDepth 100000 in
theorem qd_11 : rowF (diracModes 11) 34 = [1, 1, 1, 9, 9, 33, 61, 109, 301, 437, 1097, 1889, 3751, 7471, 12823, 26583, 45063, 88023, 155723, 282515, 517877, 897573, 1648641, 2827953, 5079538, 8769226, 15309502, 26607678, 45478866, 78894618, 133419838, 229202926, 386234362, 654879218] := by
  show rowF (List.replicate 528 23 ++ diracModes 10) 34 = _
  rw [rowF_append, qd_10]; decide +kernel

set_option maxRecDepth 100000 in
theorem qd_12 : rowF (diracModes 12) 34 = [1, 1, 1, 9, 9, 33, 61, 109, 301, 437, 1097, 1889, 3751, 7471, 12823, 26583, 45063, 88023, 155723, 282515, 517877, 897573, 1648641, 2827953, 5079538, 8769850, 15310126, 26608302, 45484482, 78900234, 133440430, 229240990, 386302378, 655067042] := by
  show rowF (List.replicate 624 25 ++ diracModes 11) 34 = _
  rw [rowF_append, qd_11]; decide +kernel

set_option maxRecDepth 100000 in
theorem qd_13 : rowF (diracModes 13) 34 = [1, 1, 1, 9, 9, 33, 61, 109, 301, 437, 1097, 1889, 3751, 7471, 12823, 26583, 45063, 88023, 155723, 282515, 517877, 897573, 1648641, 2827953, 5079538, 8769850, 15310126, 26609030, 45485210, 78900962, 133446982, 229247542, 386326402, 655111450] := by
  show rowF (List.replicate 728 27 ++ diracModes 12) 34 = _
  rw [rowF_append, qd_12]; decide +kernel

set_option maxRecDepth 100000 in
theorem qd_14 : rowF (diracModes 14) 34 = [1, 1, 1, 9, 9, 33, 61, 109, 301, 437, 1097, 1889, 3751, 7471, 12823, 26583, 45063, 88023, 155723, 282515, 517877, 897573, 1648641, 2827953, 5079538, 8769850, 15310126, 26609030, 45485210, 78901802, 133447822, 229248382, 386333962, 655119010] := by
  show rowF (List.replicate 840 29 ++ diracModes 13) 34 = _
  rw [rowF_append, qd_13]; decide +kernel

set_option maxRecDepth 100000 in
theorem qd_15 : rowF (diracModes 15) 34 = [1, 1, 1, 9, 9, 33, 61, 109, 301, 437, 1097, 1889, 3751, 7471, 12823, 26583, 45063, 88023, 155723, 282515, 517877, 897573, 1648641, 2827953, 5079538, 8769850, 15310126, 26609030, 45485210, 78901802, 133447822, 229249342, 386334922, 655119970] := by
  show rowF (List.replicate 960 31 ++ diracModes 14) 34 = _
  rw [rowF_append, qd_14]; decide +kernel

set_option maxRecDepth 100000 in
theorem qd_16 : rowF (diracModes 16) 34 = [1, 1, 1, 9, 9, 33, 61, 109, 301, 437, 1097, 1889, 3751, 7471, 12823, 26583, 45063, 88023, 155723, 282515, 517877, 897573, 1648641, 2827953, 5079538, 8769850, 15310126, 26609030, 45485210, 78901802, 133447822, 229249342, 386334922, 655121058] := by
  show rowF (List.replicate 1088 33 ++ diracModes 15) 34 = _
  rw [rowF_append, qd_15]; decide +kernel

/-- the fermionic row in reversed order -/
theorem qR0 : rp (fockF (diracModes 16)) 34 = [655121058, 386334922, 229249342, 133447822, 78901802, 45485210, 26609030, 15310126, 8769850, 5079538, 2827953, 1648641, 897573, 517877, 282515, 155723, 88023, 45063, 26583, 12823, 7471, 3751, 1889, 1097, 437, 301, 109, 61, 33, 9, 9, 1, 1, 1] := by
  rw [← rowF_reverse, qd_16]; rfl

set_option maxRecDepth 100000 in
theorem qp_1 : compRowFrom (rp (fockF (diracModes 16)) 34) (qedPhot 1) = [655121058, 386334922, 229249342, 133447822, 78901802, 45485210, 26609030, 15310126, 8769850, 5079538, 2827953, 1648641, 897573, 517877, 282515, 155723, 88023, 45063, 26583, 12823, 7471, 3751, 1889, 1097, 437, 301, 109, 61, 33, 9, 9, 1, 1, 1] := by
  rw [qR0]; decide +kernel

set_option maxRecDepth 100000 in
theorem qp_2 : compRowFrom (rp (fockF (diracModes 16)) 34) (qedPhot 2) = [1376165715, 801688259, 467994347, 270571643, 156366731, 89914811, 51267851, 29344299, 16485987, 9383835, 5203072, 2921632, 1611484, 885268, 488920, 259240, 144000, 74520, 40710, 20742, 10842, 5802, 2732, 1484, 656, 376, 163, 67, 39, 15, 9, 1, 1, 1] := by
  show compRowFrom _ (List.replicate 6 4 ++ qedPhot 1) = _
  rw [compRowFrom_append, qp_1]; decide +kernel

set_option maxRecDepth 100000 in
theorem qp_3 : compRowFrom (rp (fockF (diracModes 16)) 34) (qedPhot 3) = [2451514707, 1409991843, 807757623, 460979271, 261580359, 148064727, 83158335, 46640191, 25920103, 14379295, 7910448, 4328016, 2359404, 1269092, 685376, 362000, 193016, 100304, 52430, 26894, 13586, 7010, 3356, 1724, 800, 392, 179, 83, 39, 15, 9, 1, 1, 1] := by
  show compRowFrom _ (List.replicate 16 6 ++ qedPhot 2) = _
  rw [compRowFrom_append, qp_2]; decide +kernel

set_option maxRecDepth 100000 in
theorem qp_4 : compRowFrom (rp (fockF (diracModes 16)) 34) (qedPhot 4) = [3322879157, 1889997293, 1070338853, 603737141, 338873409, 189471537, 105324795, 58306811, 32087543, 17575655, 9566583, 5173431, 2785119, 1486367, 790241, 414185, 217481, 112529, 57800, 29384, 14756, 7460, 3626, 1754, 830, 422, 179, 83, 39, 15, 9, 1, 1, 1] := by
  show compRowFrom _ (List.replicate 30 8 ++ qedPhot 3) = _
  rw [compRowFrom_append, qp_3]; decide +kernel

set_option maxRecDepth 100000 in
theorem qp_5 : compRowFrom (rp (fockF (diracModes 16)) 34) (qedPhot 5) = [3799604597, 2147114541, 1208308341, 677165061, 377781057, 209848689, 115974387, 63805811, 34907807, 19003727, 10285455, 5532687, 2960343, 1571735, 830081, 434441, 226073, 116513, 59672, 30104, 15188, 7508, 3674, 1802, 830, 422, 179, 83, 39, 15, 9, 1, 1, 1] := by
  show compRowFrom _ (List.replicate 48 10 ++ qedPhot 4) = _
  rw [compRowFrom_append, qp_4]; decide +kernel

set_option maxRecDepth 100000 in
theorem qp_6 : compRowFrom (rp (fockF (diracModes 16)) 34) (qedPhot 6) = [4008891157, 2258184661, 1266858826, 707782186, 393703082, 218041874, 120173792, 65915576, 35973452, 19531772, 10542635, 5658827, 3018443, 1601275, 842611, 440251, 228803, 117563, 60302, 30174, 15258, 7578, 3674, 1802, 830, 422, 179, 83, 39, 15, 9, 1, 1, 1] := by
  show compRowFrom _ (List.replicate 70 12 ++ qedPhot 5) = _
  rw [compRowFrom_append, qp_5]; decide +kernel

set_option maxRecDepth 100000 in
theorem qp_7 : compRowFrom (rp (fockF (diracModes 16)) 34) (qedPhot 7) = [4089963397, 2300518597, 1288865818, 719072890, 399496730, 220943234, 121638560, 66643064, 36326156, 19704764, 10622315, 5699339, 3035627, 1609243, 846355, 441691, 229667, 117659, 60398, 30270, 15258, 7578, 3674, 1802, 830, 422, 179, 83, 39, 15, 9, 1, 1, 1] := by
  show compRowFrom _ (List.replicate 96 14 ++ qedPhot 6) = _
  rw [compRowFrom_append, qp_6]; decide +kernel

set_option maxRecDepth 100000 in
theorem qp_8 : compRowFrom (rp (fockF (diracModes 16)) 34) (qedPhot 8) = [4118909440, 2315351632, 1296475966, 722886910, 401419238, 221898062, 122101484, 66870116, 36430736, 19757936, 10644869, 5709797, 3040541, 1611133, 847489, 441817, 229793, 117785, 60398, 30270, 15258, 7578, 3674, 1802, 830, 422, 179, 83, 39, 15, 9, 1, 1, 1] := by
  show compRowFrom _ (List.replicate 126 16 ++ qedPhot 7) = _
  rw [compRowFrom_append, qp_7]; decide +kernel

set_option maxRecDepth 100000 in
theorem qp_9 : compRowFrom (rp (fockF (diracModes 16)) 34) (qedPhot 9) = [4128573120, 2320194832, 1298917246, 724099390, 402007078, 222186382, 122234284, 66937636, 36459376, 19771216, 10651109, 5712197, 3041981, 1611293, 847649, 441977, 229793, 117785, 60398, 30270, 15258, 7578, 3674, 1802, 830, 422, 179, 83, 39, 15, 9, 1, 1, 1] := by
  show compRowFrom _ (List.replicate 160 18 ++ qedPhot 8) = _
  rw [compRowFrom_append, qp_8]; decide +kernel

set_option maxRecDepth 100000 in
theorem qp_10 : compRowFrom (rp (fockF (diracModes 16)) 34) (qedPhot 10) = [4131594204, 2321695276, 1299644698, 724456186, 402171418, 222269938, 122269726, 66954070, 36467098, 19774186, 10652891, 5712395, 3042179, 1611491, 847649, 441977, 229793, 117785, 60398, 30270, 15258, 7578, 3674, 1802, 830, 422, 179, 83, 39, 15, 9, 1, 1, 1] := by
  show compRowFrom _ (List.replicate 198 20 ++ qedPhot 9) = _
  rw [compRowFrom_append, qp_9]; decide +kernel

set_option maxRecDepth 100000 in
theorem qp_11 : compRowFrom (rp (fockF (diracModes 16)) 34) (qedPhot 11) = [4132475964, 2322127756, 1299843898, 724557466, 402214378, 222289858, 122279086, 66957670, 36469258, 19774426, 10653131, 5712635, 3042179, 1611491, 847649, 441977, 229793, 117785, 60398, 30270, 15258, 7578, 3674, 1802, 830, 422, 179, 83, 39, 15, 9, 1, 1, 1] := by
  show compRowFrom _ (List.replicate 240 22 ++ qedPhot 10) = _
  rw [compRowFrom_append, qp_10]; decide +kernel

set_option maxRecDepth 100000 in
theorem qp_12 : compRowFrom (rp (fockF (diracModes 16)) 34) (qedPhot 12) = [4132713344, 2322248448, 1299895092, 724581204, 402225532, 222294148, 122281660, 66957956, 36469544, 19774712, 10653131, 5712635, 3042179, 1611491, 847649, 441977, 229793, 117785, 60398, 30270, 15258, 7578, 3674, 1802, 830, 422, 179, 83, 39, 15, 9, 1, 1, 1] := by
  show compRowFrom _ (List.replicate 286 24 ++ qedPhot 11) = _
  rw [compRowFrom_append, qp_11]; decide +kernel

set_option maxRecDepth 100000 in
theorem qp_13 : compRowFrom (rp (fockF (diracModes 16)) 34) (qedPhot 13) = [4132773488, 2322276336, 1299908196, 724586244, 402228556, 222294484, 122281996, 66958292, 36469544, 19774712, 10653131, 5712635, 3042179, 1611491, 847649, 441977, 229793, 117785, 60398, 30270, 15258, 7578, 3674, 1802, 830, 422, 179, 83, 39, 15, 9, 1, 1, 1] := by
  show compRowFrom _ (List.replicate 336 26 ++ qedPhot 12) = _
  rw [compRowFrom_append, qp_12]; decide +kernel

set_option maxRecDepth 100000 in
theorem qp_14 : compRowFrom (rp (fockF (diracModes 16)) 34) (qedPhot 14) = [4132788698, 2322282186, 1299911706, 724586634, 402228946, 222294874, 122281996, 66958292, 36469544, 19774712, 10653131, 5712635, 3042179, 1611491, 847649, 441977, 229793, 117785, 60398, 30270, 15258, 7578, 3674, 1802, 830, 422, 179, 83, 39, 15, 9, 1, 1, 1] := by
  show compRowFrom _ (List.replicate 390 28 ++ qedPhot 13) = _
  rw [compRowFrom_append, qp_13]; decide +kernel

set_option maxRecDepth 100000 in
theorem qp_15 : compRowFrom (rp (fockF (diracModes 16)) 34) (qedPhot 15) = [4132792730, 2322282634, 1299912154, 724587082, 402228946, 222294874, 122281996, 66958292, 36469544, 19774712, 10653131, 5712635, 3042179, 1611491, 847649, 441977, 229793, 117785, 60398, 30270, 15258, 7578, 3674, 1802, 830, 422, 179, 83, 39, 15, 9, 1, 1, 1] := by
  show compRowFrom _ (List.replicate 448 30 ++ qedPhot 14) = _
  rw [compRowFrom_append, qp_14]; decide +kernel

set_option maxRecDepth 100000 in
theorem qp_16 : compRowFrom (rp (fockF (diracModes 16)) 34) (qedPhot 16) = [4132793240, 2322283144, 1299912154, 724587082, 402228946, 222294874, 122281996, 66958292, 36469544, 19774712, 10653131, 5712635, 3042179, 1611491, 847649, 441977, 229793, 117785, 60398, 30270, 15258, 7578, 3674, 1802, 830, 422, 179, 83, 39, 15, 9, 1, 1, 1] := by
  show compRowFrom _ (List.replicate 510 32 ++ qedPhot 15) = _
  rw [compRowFrom_append, qp_15]; decide +kernel

theorem qrow_ok : ∀ n, n < 34 → ([4132793240, 2322283144, 1299912154, 724587082, 402228946, 222294874, 122281996, 66958292, 36469544, 19774712, 10653131, 5712635, 3042179, 1611491, 847649, 441977, 229793, 117785, 60398, 30270, 15258, 7578, 3674, 1802, 830, 422, 179, 83, 39, 15, 9, 1, 1, 1] : List Nat).getD (33 - n) 0 ^ 8 ≤ 422 ^ n := by
  decide +kernel

theorem q16_eq (n : Nat) (hn : n < 34) :
    fockQ (qedPhot 16) (fockF (diracModes 16)) n = ([4132793240, 2322283144, 1299912154, 724587082, 402228946, 222294874, 122281996, 66958292, 36469544, 19774712, 10653131, 5712635, 3042179, 1611491, 847649, 441977, 229793, 117785, 60398, 30270, 15258, 7578, 3674, 1802, 830, 422, 179, 83, 39, 15, 9, 1, 1, 1] : List Nat).getD (33 - n) 0 := by
  rw [← qp_16, compRowFrom_correct, rp_getD _ 34 (33 - n) (by omega)]; congr 1; omega

theorem q16_small (n : Nat) (hn : n < 34) :
    fockQ (qedPhot 16) (fockF (diracModes 16)) n ^ 8 ≤ 422 ^ n := by
  rw [q16_eq n hn]; exact qrow_ok n hn

/-- enlarging both cut-offs can only increase the count -/
theorem qed_mono (N N' K K' n : Nat) (hN : N ≤ N') (hK : K ≤ K') :
    fockQ (qedPhot N) (fockF (diracModes K)) n ≤ fockQ (qedPhot N') (fockF (diracModes K')) n := by
  rw [phot_split N N' hN]
  refine Nat.le_trans (fockQ_le_append _ _ _ n) (fockQ_mono_base _ n (fun m _ => ?_))
  rw [dirac_split K K' hK]; exact fockF_le_append _ _ _

/-- below energy 34 only the cut-offs N = K = 16 matter -/
theorem qed_cut (N K n : Nat) (hN : 16 ≤ N) (hK : 16 ≤ K) (hn : n < 34) :
    fockQ (qedPhot N) (fockF (diracModes K)) n = fockQ (qedPhot 16) (fockF (diracModes 16)) n := by
  rw [phot_split 16 N hN, fockQ_append_big _ _ _ _ (fun g hg => by have := phi_ge 16 N g hg; omega)]
  apply fockQ_congr_base
  intro m hm
  rw [dirac_split 16 K hK, fockF_append_big _ _ _ (fun g hg => by have := dhi_ge 16 K g hg; omega)]

/-- **Sharp Bekenstein-type bound for free QED on S³_R.**  Photons (energies k·ħc/R, 2(k²−1)
modes) and Dirac fermions with Pauli exclusion (energies (k+3/2)·ħc/R, 4(k+1)(k+2) states)
together: for all cut-offs N, K and every energy budget n·ħc/(2R), the number F of Fock states
satisfies F⁸ ≤ 422ⁿ, i.e. ln F ≤ (ln 422 / 4)·E R/(ħc). -/
theorem qed_sharp (N K n : Nat) : fockQ (qedPhot N) (fockF (diracModes K)) n ^ 8 ≤ 422 ^ n := by
  have hm := qed_mono N (max N 16) K (max K 16) n (by omega) (by omega)
  by_cases hn : n < 34
  · rw [qed_cut (max N 16) (max K 16) n (by omega) (by omega) hn] at hm
    exact Nat.le_trans (Nat.pow_le_pow_left hm 8) (q16_small n hn)
  · obtain ⟨j, rfl⟩ : ∃ j, n = 34 + j := ⟨n - 34, by omega⟩
    have h1 := qed_pow (max N 16) (max K 16) (by omega) (by omega) (34 + j)
    have h2 : (2498000 * 4 ^ (34 + j) * fockQ (qedPhot N) (fockF (diracModes K)) (34 + j)) ^ 8
        ≤ (1882225000 * 7 ^ (34 + j)) ^ 8 :=
      Nat.pow_le_pow_left (Nat.le_trans (Nat.mul_le_mul_left _ hm) h1) 8
    rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul,
      Nat.mul_comm (34 + j) 8, Nat.pow_mul, Nat.pow_mul] at h2
    have h3 := qed_big j
    have e1 : (4 : Nat) ^ 8 = 65536 := rfl
    have e2 : (7 : Nat) ^ 8 = 5764801 := rfl
    rw [e1, e2] at h2
    have e3 : (27656192 : Nat) ^ (34 + j) = 65536 ^ (34 + j) * 422 ^ (34 + j) := by
      rw [← Nat.mul_pow]
    rw [e3] at h3
    have h4 : (2498000 ^ 8 * 65536 ^ (34 + j)) * fockQ (qedPhot N) (fockF (diracModes K)) (34 + j) ^ 8
        ≤ (2498000 ^ 8 * 65536 ^ (34 + j)) * 422 ^ (34 + j) := by
      have := Nat.le_trans h2 h3
      grind
    exact Nat.le_of_mul_le_mul_left h4 (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))

/-- The constant is attained: F(8) = 422 (energy 4ħc/R) for all cut-offs N, K ≥ 16. -/
theorem qed_eight (N K : Nat) (hN : 16 ≤ N) (hK : 16 ≤ K) :
    fockQ (qedPhot N) (fockF (diracModes K)) 8 = 422 := by
  rw [qed_cut N K 8 hN hK (by omega), q16_eq 8 (by omega)]; rfl

/-- The attainment holds for every cut-off that contains the modes below energy 8: photon levels
k ≤ 4 and Dirac levels k ≤ 2. -/
theorem qed_eight_all (N K : Nat) (hN : 4 ≤ N) (hK : 3 ≤ K) :
    fockQ (qedPhot N) (fockF (diracModes K)) 8 = 422 := by
  have hlow : ∀ N' K', 4 ≤ N' → 3 ≤ K' →
      fockQ (qedPhot N') (fockF (diracModes K')) 8 = fockQ (qedPhot 4) (fockF (diracModes 3)) 8 := by
    intro N' K' hN' hK'
    rw [phot_split 4 N' hN', fockQ_append_big _ _ _ _ (fun g hg => by have := phi_ge 4 N' g hg; omega)]
    apply fockQ_congr_base
    intro m hm
    rw [dirac_split 3 K' hK', fockF_append_big _ _ _ (fun g hg => by have := dhi_ge 3 K' g hg; omega)]
  rw [hlow N K hN hK, ← hlow 16 16 (by omega) (by omega)]
  exact qed_eight 16 16 (Nat.le_refl _) (Nat.le_refl _)

/-! ### semantics of the mixed count -/

/-- cumulative generating-function identity for a bosonic mode over any base count -/
theorem fockQ_gf (f : Nat) (hf : 1 ≤ f) (r : List Nat) (b : Nat → Nat) :
    ∀ n, fockQ (f :: r) b n = sumTo (fun j => fockQ r b (n - j * f)) (n / f + 1) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [fockQ_cons, sumTo_shift]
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
      have : ∀ m, sumTo (fun j => fockQ r b (n - f - j * f)) m
          = sumTo (fun j => fockQ r b (n - (j + 1) * f)) m := by
        intro m; induction m with
        | zero => rfl
        | succ m ihm =>
          simp only [sumTo]; rw [ihm]; congr 2; rw [Nat.succ_mul]; omega
      rw [this]
    · have h1 : ¬ (1 ≤ f ∧ f ≤ n) := by omega
      simp only [h1, ite_false, Nat.add_zero]
      have : n / f = 0 := Nat.div_eq_of_lt (by omega)
      rw [this]; rfl

theorem sum_flatMap_map {α : Type} (l : List Nat) (g : Nat → List α) (c : α → Nat) :
    ((l.flatMap g).map c).sum = (l.map (fun j => ((g j).map c).sum)).sum := by
  induction l with
  | nil => rfl
  | cons j t ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

/-- the mixed count is the sum, over bosonic occupation vectors, of the base count at the
remaining energy -/
theorem fockQ_sum (b : Nat → Nat) : ∀ (L : List Nat), (∀ f ∈ L, 1 ≤ f) → ∀ n,
    fockQ L b n = ((vecs L n).map (fun v => b (n - energy L v))).sum
  | [], _, n => by simp [vecs, energy, fockQ_nil]
  | f :: r, h, n => by
    have hf : 1 ≤ f := h f (by simp)
    have hr : ∀ g ∈ r, 1 ≤ g := fun g hg => h g (by simp [hg])
    rw [fockQ_gf f hf r b n]
    simp only [vecs]
    rw [sum_flatMap_map, sum_range_eq]
    congr 1; funext j
    rw [fockQ_sum b r hr, List.map_map]
    congr 1
    apply List.map_congr_left
    intro w _
    simp only [Function.comp, energy]
    congr 1; omega

/-- explicit list of the states of the mixed system: bosonic vector `v` on `B` and fermionic 0/1
vector `w` on `Fm` with total energy ≤ n -/
def vecsQ (B Fm : List Nat) (n : Nat) : List (List Nat × List Nat) :=
  (vecs B n).flatMap (fun v => (vecsF Fm (n - energy B v)).map (fun w => (v, w)))

theorem length_vecsQ (B Fm : List Nat) (hB : ∀ f ∈ B, 1 ≤ f) (hF : ∀ f ∈ Fm, 1 ≤ f) (n : Nat) :
    (vecsQ B Fm n).length = fockQ B (fockF Fm) n := by
  rw [fockQ_sum _ B hB, vecsQ, List.length_flatMap]
  congr 1
  apply List.map_congr_left
  intro v _
  rw [List.length_map, length_vecsF Fm hF]

theorem mem_vecsQ (B Fm : List Nat) (hB : ∀ f ∈ B, 1 ≤ f) (hF : ∀ f ∈ Fm, 1 ≤ f) (n : Nat)
    (v w : List Nat) :
    (v, w) ∈ vecsQ B Fm n ↔ (v.length = B.length ∧ w.length = Fm.length ∧ (∀ x ∈ w, x ≤ 1) ∧
      energy B v + energy Fm w ≤ n) := by
  simp only [vecsQ, List.mem_flatMap, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨v', hv', w', hw', rfl, rfl⟩
    have h1 := (mem_vecs B hB n v').1 hv'
    have h2 := (mem_vecsF Fm hF _ w').1 hw'
    exact ⟨h1.1, h2.1, h2.2.1, by omega⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨v, (mem_vecs B hB n v).2 ⟨h1, by omega⟩, w, (mem_vecsF Fm hF _ w).2 ⟨h2, h3, by omega⟩,
      rfl, rfl⟩

theorem nodup_vecsQ (B Fm : List Nat) (n : Nat) : (vecsQ B Fm n).Nodup := by
  unfold vecsQ
  have hv := nodup_vecs B n
  generalize vecs B n = l at hv ⊢
  induction l with
  | nil => exact List.nodup_nil
  | cons v t ih =>
    rw [List.flatMap_cons, List.nodup_append]
    have ht := List.nodup_cons.1 hv
    refine ⟨?_, ih ht.2, ?_⟩
    · exact List.Pairwise.map _ (fun a b hab h => hab (Prod.mk.inj h).2) (nodup_vecsF Fm _)
    · intro a ha c hc hac
      obtain ⟨w, _, rfl⟩ := List.mem_map.1 ha
      obtain ⟨u, hu, hc'⟩ := List.mem_flatMap.1 hc
      obtain ⟨w', _, rfl⟩ := List.mem_map.1 hc'
      have : v = u := (Prod.mk.inj hac).1
      subst this; exact ht.1 hu

theorem qedPhot_pos : ∀ N, ∀ g ∈ qedPhot N, 1 ≤ g
  | 0 => by simp [qedPhot]
  | N + 1 => by
    intro g hg; simp only [qedPhot, List.mem_append] at hg
    rcases hg with hg | hg
    · rw [List.eq_of_mem_replicate hg]; omega
    · exact qedPhot_pos N g hg

/-- Free QED on S³_R, end to end (units ħc/(2R)): the states are exactly the pairs (photon
occupation vector, 0/1 electron–positron occupation vector) with total energy ≤ n, listed without
repetition; their number F obeys F⁸ ≤ 422ⁿ for all cut-offs, with equality at n = 8. -/
theorem qed_end_to_end (N K n : Nat) :
    (vecsQ (qedPhot N) (diracModes K) n).Nodup ∧
    (∀ v w, (v, w) ∈ vecsQ (qedPhot N) (diracModes K) n ↔
      (v.length = (qedPhot N).length ∧ w.length = (diracModes K).length ∧ (∀ x ∈ w, x ≤ 1) ∧
        energy (qedPhot N) v + energy (diracModes K) w ≤ n)) ∧
    (vecsQ (qedPhot N) (diracModes K) n).length ^ 8 ≤ 422 ^ n ∧
    (4 ≤ N → 3 ≤ K → (vecsQ (qedPhot N) (diracModes K) 8).length = 422) := by
  refine ⟨nodup_vecsQ _ _ _, mem_vecsQ _ _ (qedPhot_pos N) (dirac_pos K) n, ?_, fun hN hK => ?_⟩
  · rw [length_vecsQ _ _ (qedPhot_pos N) (dirac_pos K)]; exact qed_sharp N K n
  · rw [length_vecsQ _ _ (qedPhot_pos N) (dirac_pos K)]; exact qed_eight_all N K hN hK

end FockBekenstein
