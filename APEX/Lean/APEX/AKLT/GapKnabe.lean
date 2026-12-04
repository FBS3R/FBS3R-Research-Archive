import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Knabe's finite-size criterion (abstract operator form)

Setting: a real vector space `V` with a bilinear form `B` that is positive semidefinite
(`0 ≤ B x x`), a finite family of `B`-symmetric idempotents `P j` (orthogonal projectors,
`j : ι`), and the "Hamiltonian" `H = Σ_j P j`. A predicate `adj` marks the
pairs of projectors that may fail to commute: if `j ≠ k` and `¬ adj j k` then `P j P k = P k P j`.

Local blocks: `h_i = Σ_{a : α} P (e i a)` (`i : κ`, both finite). The combinatorics of the covering
is encoded by a weight `w j k`:
* `hw`  : `Σ_i Σ_a Σ_b f (e i a) (e i b) = Σ_j Σ_k w j k · f j k` for every `f`
  (for blocks given by finite sets, `w j k` = number of blocks containing both `j` and `k`);
* `hd`  : `Σ_i Σ_a g (e i a) = r · Σ_j g j` (every projector lies in exactly `r` blocks);
* `w j j = r`, `w j k = s` for adjacent `j ≠ k`, and `w j k ≤ s` for all `j ≠ k`.

## Main result (`knabe`)
If every block satisfies the local gap inequality `Δ·⟨x, h_i x⟩ ≤ ⟨h_i x, h_i x⟩`, then for all `x`
`(r Δ − (r − s)) · ⟨x, H x⟩ ≤ s · ⟨H x, H x⟩`,
i.e. `s·H² ≥ (rΔ − (r−s))·H` in the quadratic-form (Loewner) sense. For blocks of `n − 1`
consecutive bonds on a ring of length `N ≥ 2n − 3` one has `r = n − 1`, `s = n − 2`, which is
Knabe's bound `H² ≥ (n−1)/(n−2) · (Δ_n − 1/(n−1)) · H`.

The proof is Knabe's: expand `⟨Hx,Hx⟩ = Σ_{j,k} ⟨P_j x, P_k x⟩`, `Σ_i ⟨h_i x, h_i x⟩ =
Σ_{j,k} w_{jk} ⟨P_j x, P_k x⟩`, and use `⟨P_j x, P_k x⟩ = ‖P_j P_k x‖² ≥ 0` for commuting
non-adjacent pairs.
-/

namespace APEX.AKLT.Gap

open BigOperators Finset

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- For commuting symmetric idempotents, `B (P x) (Q x) = B (P Q x) (P Q x) ≥ 0`. -/
theorem cross_nonneg (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hpos : ∀ x, 0 ≤ B x x)
    (P Q : V →ₗ[ℝ] V) (hP : ∀ x y, B x (P y) = B (P x) y) (hQ : ∀ x y, B x (Q y) = B (Q x) y)
    (hPP : ∀ x, P (P x) = P x) (hQQ : ∀ x, Q (Q x) = Q x) (hPQ : ∀ x, P (Q x) = Q (P x))
    (x : V) : 0 ≤ B (P x) (Q x) := by
  have e1 : P (Q x) = P (Q (P (Q x))) := by
    rw [← hPQ (Q x), hPP, hQQ] -- P (Q (P (Q x))) = P (P (Q (Q x)))
  have : B (P x) (Q x) = B (P (Q x)) (P (Q x)) := by
    calc B (P x) (Q x) = B x (P (Q x)) := (hP _ _).symm
      _ = B x (P (Q (P (Q x)))) := by rw [← e1]
      _ = B (P x) (Q (P (Q x))) := hP _ _
      _ = B (Q (P x)) (P (Q x)) := hQ _ _
      _ = B (P (Q x)) (P (Q x)) := by rw [hPQ]
  rw [this]; exact hpos _

/-- **Knabe's operator inequality**, abstract form. -/
theorem knabe {ι κ α : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype α]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hpos : ∀ x, 0 ≤ B x x)
    (P : ι → V →ₗ[ℝ] V) (hsa : ∀ j x y, B x (P j y) = B (P j x) y)
    (hid : ∀ j x, P j (P j x) = P j x)
    (adj : ι → ι → Prop) (hcomm : ∀ j k, j ≠ k → ¬ adj j k → ∀ x, P j (P k x) = P k (P j x))
    (e : κ → α → ι) (w : ι → ι → ℝ) (r s Δ : ℝ)
    (hw : ∀ f : ι → ι → ℝ, ∑ i, ∑ a, ∑ b, f (e i a) (e i b) = ∑ j, ∑ k, w j k * f j k)
    (hd : ∀ g : ι → ℝ, ∑ i, ∑ a, g (e i a) = r * ∑ j, g j)
    (hwd : ∀ j, w j j = r) (hwadj : ∀ j k, j ≠ k → adj j k → w j k = s)
    (hwle : ∀ j k, j ≠ k → w j k ≤ s)
    (hloc : ∀ i x, Δ * B x (∑ a, P (e i a) x) ≤ B (∑ a, P (e i a) x) (∑ a, P (e i a) x))
    (x : V) :
    (r * Δ - (r - s)) * B x (∑ j, P j x) ≤ s * B (∑ j, P j x) (∑ j, P j x) := by
  set m : ι → ι → ℝ := fun j k => B (P j x) (P k x) with hm
  have hdiag : ∀ j, B x (P j x) = m j j := fun j => by
    show B x (P j x) = B (P j x) (P j x)
    conv_lhs => rw [← hid j x]
    exact hsa j x (P j x)
  have hsq : ∀ (u : α → ι),
      B (∑ a, P (u a) x) (∑ b, P (u b) x) = ∑ a, ∑ b, m (u a) (u b) := by
    intro u
    simp only [map_sum, LinearMap.sum_apply, hm]
    rw [Finset.sum_comm]
  have hlin : ∀ (u : α → ι), B x (∑ a, P (u a) x) = ∑ a, m (u a) (u a) := by
    intro u; simp only [map_sum, hdiag]
  have e2 : B (∑ j, P j x) (∑ k, P k x) = ∑ j, ∑ k, m j k := by
    simp only [map_sum, LinearMap.sum_apply, hm]
    rw [Finset.sum_comm]
  have e1 : B x (∑ j, P j x) = ∑ j, m j j := by simp only [map_sum, hdiag]
  -- off-diagonal non-adjacent terms are nonnegative
  have hcross : ∀ j k, j ≠ k → ¬ adj j k → 0 ≤ m j k := fun j k hjk ha =>
    cross_nonneg B hpos (P j) (P k) (hsa j) (hsa k) (hid j) (hid k) (hcomm j k hjk ha) x
  -- sum of local inequalities
  have hsum : Δ * (r * ∑ j, m j j) ≤ ∑ j, ∑ k, w j k * m j k := by
    have := Finset.sum_le_sum fun i (_ : i ∈ (univ : Finset κ)) => hloc i x
    simp only [hlin, hsq] at this
    rw [← Finset.mul_sum, hd (fun j => m j j), hw m] at this
    exact this
  -- termwise comparison
  have hterm : ∀ j k, w j k * m j k + (if j = k then s - r else 0) * m j k ≤ s * m j k := by
    intro j k
    by_cases hjk : j = k
    · subst hjk; simp only [hwd, ite_true]; exact le_of_eq (by ring)
    · simp only [hjk, ite_false, zero_mul, add_zero]
      by_cases ha : adj j k
      · rw [hwadj j k hjk ha]
      · exact mul_le_mul_of_nonneg_right (hwle j k hjk) (hcross j k hjk ha)
  have hcomp : ∑ j, ∑ k, w j k * m j k + (s - r) * ∑ j, m j j ≤ s * ∑ j, ∑ k, m j k := by
    have h2 := Finset.sum_le_sum fun j (_ : j ∈ (univ : Finset ι)) =>
      Finset.sum_le_sum fun k (_ : k ∈ (univ : Finset ι)) => hterm j k
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at h2
    have h3 : ∀ j, ∑ k, (if j = k then s - r else 0) * m j k = (s - r) * m j j := by
      intro j; simp [ite_mul]
    simp only [h3, ← Finset.mul_sum] at h2
    exact h2
  rw [e1, e2]
  nlinarith [hsum, hcomp]

end APEX.AKLT.Gap

