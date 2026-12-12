import Mathlib
set_option autoImplicit false
namespace APEX.Family381.FiniteWindow

def delta (f : ℕ → ℚ) : ℕ → ℕ → ℚ
  | 0, n => f n
  | k+1, n => delta f k (n+1) - delta f k n

theorem window_bound (f : ℕ → ℚ) (k n m : ℕ) (eps : ℚ)
    (h : ∀ j : ℕ, j ≤ k → |f (n+j) - f (m+j)| ≤ eps) :
    |delta f k n - delta f k m| ≤ (2 : ℚ)^k * eps := by
  induction k generalizing n m with
  | zero => simpa [delta] using h 0 (Nat.zero_le 0)
  | succ k ih =>
    have h0 := ih n m (fun j hj => h j (by omega))
    have h1 := ih (n+1) (m+1) (by
      intro j hj
      have hh := h (j+1) (by omega)
      simpa only [Nat.add_assoc, Nat.add_comm 1 j] using hh)
    have h0' := abs_le.mp h0
    have h1' := abs_le.mp h1
    have hs : (2 : ℚ)^(k+1) * eps = 2 * ((2 : ℚ)^k * eps) := by
      rw [pow_succ]
      ring
    simp only [delta]
    rw [hs]
    apply abs_le.mpr
    constructor <;> linarith [h0'.1, h0'.2, h1'.1, h1'.2]

theorem finite_window_separation (f : ℕ → ℚ) (k n m : ℕ) (a b : ℚ)
    (ha : a ≠ 0) (h : ∀ x : ℕ, delta f k x = a * (x : ℚ) + b)
    (hw : ∀ j : ℕ, j ≤ k → f (n+j) = f (m+j)) : n = m := by
  have hd := window_bound f k n m 0 (by
    intro j hj
    simp [hw j hj])
  rw [h n, h m, mul_zero] at hd
  have hz : a * ((n : ℚ) - (m : ℚ)) = 0 := by
    have he := abs_le.mp hd
    have heq : a * (n : ℚ) + b - (a * (m : ℚ) + b) = 0 := by linarith [he.1, he.2]
    calc
      a * ((n : ℚ) - (m : ℚ)) = a * (n : ℚ) + b - (a * (m : ℚ) + b) := by ring
      _ = 0 := heq
  have he : (n : ℚ) = (m : ℚ) := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left ha)
  exact_mod_cast he

theorem robust_separation (f : ℕ → ℚ) (k n m : ℕ) (a b eps : ℚ)
    (h : ∀ x : ℕ, delta f k x = a * (x : ℚ) + b)
    (hw : ∀ j : ℕ, j ≤ k → |f (n+j) - f (m+j)| ≤ eps) :
    |a| * |(n : ℚ) - (m : ℚ)| ≤ (2 : ℚ)^k * eps := by
  have hd := window_bound f k n m eps hw
  rw [h n, h m, show a * (n : ℚ) + b - (a * (m : ℚ) + b) =
    a * ((n : ℚ) - (m : ℚ)) by ring, abs_mul] at hd
  exact hd

theorem affine_of_constant_next (f : ℕ → ℚ) (k : ℕ) (a : ℚ)
    (h : ∀ n : ℕ, delta f (k+1) n = a) :
    ∀ n : ℕ, delta f k n = a * (n : ℚ) + delta f k 0 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have hn := h n
    change delta f k (n+1) - delta f k n = a at hn
    calc
      delta f k (n+1) = delta f k n + a := by linarith
      _ = a * ((n+1 : ℕ) : ℚ) + delta f k 0 := by
        rw [ih, Nat.cast_add, Nat.cast_one]
        ring

theorem orbit_injective {M : Type} (step : M → M) (X : ℕ → M)
    (v : M → ℚ) (k : ℕ) (a : ℚ) (ha : a ≠ 0)
    (hs : ∀ n : ℕ, X (n+1) = step (X n))
    (hp : ∀ n : ℕ, delta (fun i => v (X i)) (k+1) n = a) :
    Function.Injective X := by
  intro n m he
  have hw : ∀ j : ℕ, X (n+j) = X (m+j) := by
    intro j
    induction j with
    | zero => simpa using he
    | succ j ih =>
      calc
        X (n+(j+1)) = X ((n+j)+1) := by rw [Nat.add_assoc]
        _ = step (X (n+j)) := hs (n+j)
        _ = step (X (m+j)) := congrArg step ih
        _ = X ((m+j)+1) := (hs (m+j)).symm
        _ = X (m+(j+1)) := by rw [Nat.add_assoc]
  exact finite_window_separation (fun i => v (X i)) k n m a
    (delta (fun i => v (X i)) k 0) ha (affine_of_constant_next _ _ _ hp)
    (fun j _ => congrArg v (hw j))

#print axioms affine_of_constant_next
#print axioms orbit_injective
#print axioms window_bound
#print axioms finite_window_separation
#print axioms robust_separation
end APEX.Family381.FiniteWindow
