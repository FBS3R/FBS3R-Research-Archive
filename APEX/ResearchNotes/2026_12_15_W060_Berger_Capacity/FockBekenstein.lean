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

end FockBekenstein
