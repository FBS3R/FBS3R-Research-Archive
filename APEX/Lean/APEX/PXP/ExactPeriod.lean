import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

namespace APEX.PXP.ExactPeriod
open Finset
variable {A : Type*}

def Tail (x : ℕ → A) (N d : ℕ) : Prop := ∀ n ≥ N, x (n+d) = x n

theorem tail_mono {x : ℕ → A} {N M d : ℕ} (h : Tail x N d) (hl : N ≤ M) :
    Tail x M d := fun n hn => h n (hl.trans hn)

theorem tail_mul {x : ℕ → A} {N d : ℕ} (h : Tail x N d) (k : ℕ) : Tail x N (d*k) := by
  intro n hn
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, h _ (by omega), ih]

/-- Every positive eventual period has the same earliest starting point. -/
theorem tail_transfer {x : ℕ → A} {S N d T : ℕ}
    (hd : Tail x S d) (hpos : 0 < d) (ht : Tail x N T) : Tail x S T := by
  intro n hn
  have H : N ≤ n+d*N := by
    have := Nat.mul_le_mul_right N (show 1 ≤ d by omega)
    simp only [one_mul] at this
    omega
  calc
    x (n+T) = x (n+T+d*N) := (tail_mul hd N _ (by omega)).symm
    _ = x (n+d*N+T) := by congr 1; omega
    _ = x (n+d*N) := ht _ H
    _ = x n := tail_mul hd N _ hn

theorem tail_remainder {x : ℕ → A} {N d T : ℕ}
    (hd : Tail x N d) (ht : Tail x N T) : Tail x N (d%T) := by
  intro n hn
  have H := tail_mul ht (d/T) (n+d%T) (by omega)
  rw [Nat.add_assoc, Nat.mod_add_div] at H
  exact H.symm.trans (hd n hn)

theorem tail_iff_window {x : ℕ → A} {N T d : ℕ} (hT : Tail x N T) (ht : 0 < T) :
    Tail x N d ↔ ∀ i ∈ range T, x (N+i+d) = x (N+i) := by
  constructor
  · intro h i _
    exact h _ (by omega)
  · intro h n hn
    let i := (n-N)%T
    let k := (n-N)/T
    have D : n = N+i+T*k := by
      rw [Nat.add_assoc]
      dsimp [i,k]
      rw [Nat.mod_add_div]
      omega
    rw [D, show N+i+T*k+d = N+i+d+T*k by omega,
      tail_mul hT k _ (by omega), tail_mul hT k _ (by omega)]
    exact h i (mem_range.mpr (Nat.mod_lt _ ht))

variable [DecidableEq A]

def periods (x : ℕ → A) (N T : ℕ) : Finset ℕ :=
  (range (T+1)).filter (fun d => 0 < d ∧ ∀ i ∈ range T, x (N+i+d) = x (N+i))

theorem mem_periods {x : ℕ → A} {N T d : ℕ} (hT : Tail x N T) (ht : 0 < T) :
    d ∈ periods x N T ↔ d ≤ T ∧ 0 < d ∧ Tail x N d := by
  simp [periods, tail_iff_window hT ht]

theorem periods_nonempty {x : ℕ → A} {N T : ℕ} (hT : Tail x N T) (ht : 0 < T) :
    (periods x N T).Nonempty :=
  ⟨T, (mem_periods hT ht).mpr ⟨le_rfl,ht,hT⟩⟩

def exactPeriod (x : ℕ → A) (N T : ℕ) : ℕ :=
  if h : (periods x N T).Nonempty then (periods x N T).min' h else 0

def exactPreperiod (x : ℕ → A) (N T : ℕ) : ℕ :=
  ((range N).filter (fun n => x (n+T) ≠ x n)).sup (·+1)

theorem exactPeriod_mem {x : ℕ → A} {N T : ℕ} (hT : Tail x N T) (ht : 0 < T) :
    exactPeriod x N T ∈ periods x N T := by
  simp only [exactPeriod, dite_eq_left (periods_nonempty hT ht), min'_mem]

theorem exactPeriod_dvd_iff {x : ℕ → A} {N T d : ℕ} (hT : Tail x N T) (ht : 0 < T) :
    Tail x N d ↔ exactPeriod x N T ∣ d := by
  let k := exactPeriod x N T
  have hk := (mem_periods hT ht).mp (exactPeriod_mem hT ht)
  change Tail x N d ↔ k ∣ d
  constructor
  · intro hd
    apply Nat.dvd_of_mod_eq_zero
    by_contra h
    have E : d%k ∈ periods x N T := (mem_periods hT ht).mpr
      ⟨(Nat.mod_lt _ hk.2.1).le.trans hk.1, Nat.pos_of_ne_zero h, tail_remainder hd hk.2.2⟩
    have H : k ≤ d%k := by
      conv_lhs => unfold k exactPeriod
      conv_lhs => rw [dite_eq_left (periods_nonempty hT ht)]
      exact min'_le _ _ E
    exact (not_le_of_gt (Nat.mod_lt _ hk.2.1)) H
  · rintro ⟨j,rfl⟩
    exact tail_mul hk.2.2 j

theorem exactPreperiod_le_iff {x : ℕ → A} {N T S : ℕ} (hT : Tail x N T) :
    exactPreperiod x N T ≤ S ↔ Tail x S T := by
  constructor
  · intro h n hn
    by_contra hne
    have hlt : n < N := by
      by_contra H
      exact hne (hT n (by omega))
    have hm : n ∈ (range N).filter (fun n => x (n+T) ≠ x n) :=
      mem_filter.mpr ⟨mem_range.mpr hlt,hne⟩
    have H : n+1 ≤ exactPreperiod x N T := le_sup (f := (·+1)) hm
    omega
  · intro h
    apply Finset.sup_le
    intro n hn
    have H := (mem_filter.mp hn).2
    by_contra hs
    exact H (h n (by omega))

/-- Exact, simultaneous characterization of all starting indices and
positive shifts from any certified eventual period and cutoff. -/
theorem exact_classification {x : ℕ → A} {N T S d : ℕ}
    (hT : Tail x N T) (ht : 0 < T) (hd : 0 < d) :
    Tail x S d ↔ exactPreperiod x N T ≤ S ∧ exactPeriod x N T ∣ d := by
  constructor
  · intro h
    exact ⟨(exactPreperiod_le_iff hT).mpr (tail_transfer h hd hT),
      (exactPeriod_dvd_iff hT ht).mp (tail_transfer hT ht h)⟩
  · rintro ⟨hs,hdiv⟩
    exact tail_transfer ((exactPreperiod_le_iff hT).mp hs) ht
      ((exactPeriod_dvd_iff hT ht).mpr hdiv)

#print axioms exact_classification
end APEX.PXP.ExactPeriod
