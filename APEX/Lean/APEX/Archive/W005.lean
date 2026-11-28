import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Algebra.Order.Field

/-!
# FBS3R-W005, claim #2 — refutation (simple connectivity does not give local connectivity)

Original claim (FBS3R-W005, claim index 2, quoted verbatim as data):
«Из односвязности (π₁ = 0) локальных областей следует локальная связность.»
("Simple connectivity (π₁ = 0) of the local regions implies local connectivity.")

Counterexample: the **harmonic fan**
`S = ⋃_{y ∈ Y} {(t, t y) : 0 ≤ t ≤ 1}`, `Y = {0} ∪ {1/(n+1) : n ∈ ℕ}` ⊆ ℝ².

We prove (`harmonic_fan_counterexample`):
* `S` is star-convex with respect to `0`;
* `S` (as a subspace) is a `ContractibleSpace` and a `PathConnectedSpace`;
* `S` is **not** a `LocallyConnectedSpace` (it fails at the point `(1,0)`).

Deviation from the closure-plan Lean target: the target asked for `SimplyConnectedSpace S`.
The module `Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected` is not built in the
available Mathlib, so we prove the strictly stronger `ContractibleSpace S`; in Mathlib a
contractible space is simply connected (instance `SimplyConnectedSpace.ofContractible`).
Hence the implication "π₁ = 0 ⇒ locally connected" is false: claim DISPROVED.
-/

namespace APEX.Archive.W005

open Set Topology

/-- Slopes of the harmonic fan. -/
noncomputable def Y : Set ℝ := insert 0 (range fun n : ℕ => 1 / ((n : ℝ) + 1))

/-- The harmonic fan. -/
def S : Set (ℝ × ℝ) := {p | ∃ t ∈ Icc (0 : ℝ) 1, ∃ y ∈ Y, p = (t, t * y)}

lemma starConvex_S : StarConvex ℝ 0 S := by
  intro p hp a b ha hb hab
  obtain ⟨t, ⟨ht0, ht1⟩, y, hy, rfl⟩ := hp
  refine ⟨b * t, ⟨mul_nonneg hb ht0, ?_⟩, y, hy, ?_⟩
  · calc b * t ≤ 1 * 1 := mul_le_mul (by linarith) ht1 ht0 (by norm_num)
      _ = 1 := by norm_num
  · ext <;> simp [Prod.smul_mk]; ring

lemma zero_mem_S : (0 : ℝ × ℝ) ∈ S :=
  ⟨0, ⟨le_refl _, zero_le_one⟩, 0, mem_insert _ _, by simp; rfl⟩

lemma slope_mem (p : ℝ × ℝ) (hp : p ∈ S) (h1 : p.1 ≠ 0) : p.2 / p.1 ∈ Y := by
  obtain ⟨t, _, y, hy, rfl⟩ := hp
  simp only at h1 ⊢
  rwa [mul_div_cancel_left₀ y h1]

/-- A preconnected subset of `Y` containing `0` is `{0}`. -/
lemma preconnected_sub_Y {I : Set ℝ} (hI : IsPreconnected I) (hIY : I ⊆ Y) (h0 : (0 : ℝ) ∈ I)
    {v : ℝ} (hv : v ∈ I) : v = 0 := by
  by_contra hne
  have hvY := hIY hv
  rcases hvY with h | ⟨n, rfl⟩
  · exact hne h
  set w : ℝ := (1 / ((n : ℝ) + 2) + 1 / ((n : ℝ) + 1)) / 2
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hlt : 1 / ((n : ℝ) + 2) < 1 / ((n : ℝ) + 1) :=
    one_div_lt_one_div_of_lt hn1 (by linarith)
  have hpos : 0 < 1 / ((n : ℝ) + 2) := by positivity
  have hw1 : 1 / ((n : ℝ) + 2) < w := by simp only [w]; linarith
  have hw2 : w < 1 / ((n : ℝ) + 1) := by simp only [w]; linarith
  have hwI : w ∈ I := hI.Icc_subset h0 hv ⟨by linarith, hw2.le⟩
  rcases hIY hwI with h | ⟨m, hm⟩
  · linarith
  · rw [← hm] at hw1 hw2
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have a1 : (n : ℝ) + 1 < (m : ℝ) + 1 := (one_div_lt_one_div hm1 hn1).1 hw2
    have a2 : (m : ℝ) + 1 < (n : ℝ) + 2 := (one_div_lt_one_div (by positivity) hm1).1 hw1
    have b1 : n < m := by exact_mod_cast (by linarith : (n : ℝ) < m)
    have b2 : m < n + 1 := by exact_mod_cast (by linarith : (m : ℝ) < n + 1)
    omega

/-- The harmonic fan is not locally connected. -/
theorem not_locallyConnected : ¬ LocallyConnectedSpace S := by
  intro hLC
  let q : S := ⟨(1, 0), ⟨1, ⟨zero_le_one, le_refl _⟩, 0, mem_insert _ _, by simp⟩⟩
  let U : Set S := {x | dist x q < 1 / 4}
  have hU : IsOpen U := Metric.isOpen_ball
  have hqU : q ∈ U := by simp [U]
  set C := connectedComponentIn U q
  have hCo : IsOpen C := hU.connectedComponentIn
  have hqC : q ∈ C := mem_connectedComponentIn hqU
  have hCU : C ⊆ U := connectedComponentIn_subset U q
  -- first coordinates are positive on U
  have hpos : ∀ x ∈ U, (1 : ℝ) / 2 < (x : ℝ × ℝ).1 := by
    intro x hx
    have hx' : dist (x : ℝ × ℝ) (1, 0) < 1 / 4 := hx
    have h1 : dist (x : ℝ × ℝ).1 1 < 1 / 4 :=
      lt_of_le_of_lt (le_max_left _ _) (by simpa [Prod.dist_eq] using hx')
    rw [Real.dist_eq, abs_lt] at h1
    linarith
  -- slope map
  let σ : S → ℝ := fun x => (x : ℝ × ℝ).2 / (x : ℝ × ℝ).1
  have hσ : ContinuousOn σ C := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.div
    · exact (continuous_snd.comp continuous_subtype_val).continuousAt
    · exact (continuous_fst.comp continuous_subtype_val).continuousAt
    · have := hpos x (hCU hx); linarith
  have hI : IsPreconnected (σ '' C) := isPreconnected_connectedComponentIn.image σ hσ
  have hIY : σ '' C ⊆ Y := by
    rintro _ ⟨x, hx, rfl⟩
    exact slope_mem x x.2 (by have := hpos x (hCU hx); linarith)
  have h0 : (0 : ℝ) ∈ σ '' C := ⟨q, hqC, by simp [σ, q]⟩
  have hC0 : ∀ x ∈ C, (x : ℝ × ℝ).2 = 0 := by
    intro x hx
    have hv := preconnected_sub_Y hI hIY h0 ⟨x, hx, rfl⟩
    have hx1 : (x : ℝ × ℝ).1 ≠ 0 := by have := hpos x (hCU hx); linarith
    simp only [σ, div_eq_zero_iff] at hv
    rcases hv with h | h
    · exact h
    · exact absurd h hx1
  -- C is a neighbourhood of q, but points (1, 1/(n+1)) approach q
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hCo q hqC
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  let z : S := ⟨(1, 1 / ((n : ℝ) + 1)),
    ⟨1, ⟨zero_le_one, le_refl _⟩, 1 / ((n : ℝ) + 1), mem_insert_of_mem _ ⟨n, rfl⟩, by simp⟩⟩
  have hz : z ∈ Metric.ball q ε := by
    show dist (z : ℝ × ℝ) (q : ℝ × ℝ) < ε
    have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    simp only [z, q, Prod.dist_eq, dist_self, Real.dist_eq, sub_zero, abs_of_pos hp]
    exact max_lt hε hn
  have := hC0 z (hball hz)
  simp only [z] at this
  have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith

/-- **W005 #2 is false.** The harmonic fan is star-convex (hence contractible, hence simply
connected) and path-connected, but not locally connected. -/
theorem harmonic_fan_counterexample :
    ∃ S : Set (ℝ × ℝ), StarConvex ℝ 0 S ∧ ContractibleSpace S ∧ PathConnectedSpace S ∧
      ¬ LocallyConnectedSpace S :=
  ⟨S, starConvex_S, starConvex_S.contractibleSpace (Set.nonempty_of_mem zero_mem_S),
    isPathConnected_iff_pathConnectedSpace.1 (starConvex_S.isPathConnected zero_mem_S),
    not_locallyConnected⟩

end APEX.Archive.W005

