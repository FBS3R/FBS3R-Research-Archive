namespace FockBekenstein

theorem wsum_bounded_review (A c : Nat → Nat) (r n : Nat)
    (ha : ∀ k, k < n → A k ≤ r^k)
    (hc : ∀ j, 1 ≤ j → c j ≤ r^j) :
    ∀ m, m ≤ n → wsum A n c m ≤ m*r^n
  | 0, _ => by simp [wsum]
  | m+1, hm => by
    simp only [wsum]
    have h1 := ha (n-(m+1)) (by omega)
    have h2 := hc (m+1) (by omega)
    have hk : c (m+1)*A (n-(m+1)) ≤ r^n := by
      calc
        _ ≤ r^(m+1)*r^(n-(m+1)) := Nat.mul_le_mul h2 h1
        _ = r^n := by rw [← Nat.pow_add]; congr 1; omega
    have hi := wsum_bounded_review A c r n ha hc m (by omega)
    calc
      _ ≤ r^n+m*r^n := Nat.add_le_add hk hi
      _ = (m+1)*r^n := by rw [Nat.add_mul, Nat.one_mul]; omega

/-- Abstract certificate: a nonnegative sequence satisfying the cumulative
coefficient recurrence and geometric coefficient bounds obeys the geometric bound.
The identification of the recurrence with Fock dimensions is a separate
conventional proof in the paper. -/
theorem recurrence_geometric_review (A c : Nat → Nat) (r : Nat)
    (h0 : A 0 = 1) (hrec : ∀ n, n*A n = wsum A n c n)
    (hc : ∀ j, 1 ≤ j → c j ≤ r^j) : ∀ n, A n ≤ r^n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    by_cases hn : n=0
    · subst n; simp [h0]
    · have h := wsum_bounded_review A c r n ih hc n (Nat.le_refl n)
      rw [← hrec n] at h
      exact Nat.le_of_mul_le_mul_left h (by omega)

end FockBekenstein
#print axioms FockBekenstein.recurrence_geometric_review
