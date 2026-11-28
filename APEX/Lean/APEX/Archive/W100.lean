import APEX.Quantum.Contractivity

/-!
# FBS3R-W100 (2026-11-09, *Exact Braid Algebra and Diamond-Norm Bounds for a Phenomenological
Noisy Fibonacci Anyon Qubit*)

Audit claim `FBS3R-W100#3` (status OPEN; APEX-QI-4 gave only post-composition). Original audit
text: «Телескопическая оценка для цепочек.»  Paper, Thm 7.1 (Telescoping diamond bound):
*Suppose `E_j` and `U_j` are CPTP maps with compatible input/output spaces for `j = 1,…,n`. Then
`‖E_n ∘ ⋯ ∘ E_1 − U_n ∘ ⋯ ∘ U_1‖_⋄ ≤ Σ_j ‖E_j − U_j‖_⋄`.*

## Proved (for the APEX state-input diamond distance `APEX.Quantum.diamondDist`)
* `diamondDist_triangle`: triangle inequality for Kraus channels.
* `diamondDist_precomp_le`: pre-composition monotonicity `d(E∘Φ, U∘Φ) ≤ d(E, U)` for channels on
  a common space (`Φ ⊗ id` maps density matrices to density matrices).
* `diamondDist_self`: `d(Φ, Φ) = 0`.
* `diamondDist_telescope`: for channel sequences `E j, U j : M_n → M_n`,
  `d(E_{k−1}∘⋯∘E_0, U_{k−1}∘⋯∘U_0) ≤ Σ_{j<k} d(E_j, U_j)`.
**Variant:** all channels act on one common matrix space `M_n` (as for gate sequences on a fixed
qubit/anyon register). The reason is that `APEX.Quantum.diamondDist` uses an ancilla of the
input dimension; for maps between different spaces pre-composition would need the comparison of
diamond distances with different ancilla sizes (not formalised). Identification of
`diamondDist` with the standard diamond norm is not formalised (as in APEX-QI-3).
-/

namespace APEX.Archive.W100

open Matrix APEX.Quantum

variable {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]

local notation "Ch" => Matrix n n ℂ → Matrix n n ℂ

theorem diamondDist_nonneg {Φ Ψ : Ch} (hΦ : IsKrausChannel Φ) (hΨ : IsKrausChannel Ψ) :
    0 ≤ diamondDist Φ Ψ :=
  (traceNorm_nonneg _).trans (le_diamondDist hΦ hΨ (ketbra_posSemidef (omega n))
    (by rw [trace_ketbra, omega_norm]))

theorem diamondDist_triangle {Φ Θ Ψ : Ch} (hΦ : IsKrausChannel Φ) (hΘ : IsKrausChannel Θ)
    (hΨ : IsKrausChannel Ψ) : diamondDist Φ Ψ ≤ diamondDist Φ Θ + diamondDist Θ Ψ := by
  refine csSup_le ⟨_, ketbra (omega n), ketbra_posSemidef _, by rw [trace_ketbra, omega_norm],
    rfl⟩ ?_
  rintro r ⟨σ, hσ, hσt, rfl⟩
  have h1 := ((hΦ.tensorId (k := n)).posSemidef_apply hσ).1
  have h2 := ((hΘ.tensorId (k := n)).posSemidef_apply hσ).1
  have h3 := ((hΨ.tensorId (k := n)).posSemidef_apply hσ).1
  have e : ampliate Φ n σ - ampliate Ψ n σ =
      (ampliate Φ n σ - ampliate Θ n σ) + (ampliate Θ n σ - ampliate Ψ n σ) := by abel
  rw [e]
  exact (traceNorm_add_le (h1.sub h2) (h2.sub h3)).trans
    (add_le_add (le_diamondDist hΦ hΘ hσ hσt) (le_diamondDist hΘ hΨ hσ hσt))

theorem diamondDist_precomp_le {E U Φ : Ch} (hE : IsKrausChannel E) (hU : IsKrausChannel U)
    (hΦ : IsKrausChannel Φ) : diamondDist (E ∘ Φ) (U ∘ Φ) ≤ diamondDist E U := by
  refine csSup_le ⟨_, ketbra (omega n), ketbra_posSemidef _, by rw [trace_ketbra, omega_norm],
    rfl⟩ ?_
  rintro r ⟨σ, hσ, hσt, rfl⟩
  rw [ampliate_comp, ampliate_comp]
  obtain ⟨hp, ht⟩ := (hΦ.tensorId (k := n)).density hσ hσt
  exact le_diamondDist hE hU hp ht

theorem diamondDist_self {Φ : Ch} (hΦ : IsKrausChannel Φ) : diamondDist Φ Φ = 0 := by
  refine le_antisymm ?_ (diamondDist_nonneg hΦ hΦ)
  refine csSup_le ⟨_, ketbra (omega n), ketbra_posSemidef _, by rw [trace_ketbra, omega_norm],
    rfl⟩ ?_
  rintro r ⟨σ, -, -, rfl⟩
  rw [sub_self, (traceNorm_eq_zero_iff _).2 rfl]

/-- `compN E k = E (k-1) ∘ ⋯ ∘ E 0`. -/
def compN (E : ℕ → Ch) : ℕ → Ch
  | 0 => fun ρ => ρ
  | k + 1 => E k ∘ compN E k

theorem compN_isKraus {E : ℕ → Ch} (hE : ∀ j, IsKrausChannel (E j)) :
    ∀ k, IsKrausChannel (compN E k)
  | 0 => isKrausChannel_id
  | k + 1 => (compN_isKraus hE k).comp (hE k)

/-- **Thm 7.1 of W100 (telescoping bound).** -/
theorem diamondDist_telescope {E U : ℕ → Ch} (hE : ∀ j, IsKrausChannel (E j))
    (hU : ∀ j, IsKrausChannel (U j)) (k : ℕ) :
    diamondDist (compN E k) (compN U k) ≤ ∑ j ∈ Finset.range k, diamondDist (E j) (U j) := by
  induction k with
  | zero => simp [compN, diamondDist_self isKrausChannel_id]
  | succ k ih =>
    have hA := compN_isKraus hE k
    have hB := compN_isKraus hU k
    rw [Finset.sum_range_succ]
    calc diamondDist (compN E (k + 1)) (compN U (k + 1))
        ≤ diamondDist (E k ∘ compN E k) (E k ∘ compN U k) +
            diamondDist (E k ∘ compN U k) (U k ∘ compN U k) :=
          diamondDist_triangle (hA.comp (hE k)) (hB.comp (hE k)) (hB.comp (hU k))
      _ ≤ diamondDist (compN E k) (compN U k) + diamondDist (E k) (U k) :=
          add_le_add (diamondDist_comp_le hA hB (hE k)) (diamondDist_precomp_le (hE k) (hU k) hB)
      _ ≤ _ := by linarith

end APEX.Archive.W100

