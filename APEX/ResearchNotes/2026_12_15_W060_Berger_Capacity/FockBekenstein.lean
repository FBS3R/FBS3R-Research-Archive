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

end FockBekenstein
