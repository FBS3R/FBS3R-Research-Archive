import APEX.Transfer.Universal

/-!
# Universal constraint automata: kernel-checked sanity examples

* `odd_moment_ne_zero` : for the free 3-state automaton (`Q = Fin 3`, all pairs allowed,
  every change allowed), `Tr (chainMat 1)^3 = 6 ≠ 0`: odd moments do **not** vanish in general
  (they vanish in PXP because there the move graph is bipartite), so the exponent
  `⌊k/2⌋ + 1` for odd `k` in `chain_rational` / `ring_rational` is not vacuous.
* `ring_odd_moment` : same automaton on the ring with `n = 2`: `Tr (ringMat 2)^3 = 36`.
* `pxp_denominator` : for PXP (`Q = Bool`, `R a b ↔ ¬(a ∧ b)`) the universal denominator
  `det(1 - z T0)` is `1 - z - z²`, recovering `APEX.PXP.pxp_moment_rational` (up to the degree
  bound, which is not part of the universal theorem).
-/

namespace APEX.Transfer.Universal

theorem odd_moment_ne_zero :
    Matrix.trace (chainMat (fun _ _ : Fin 3 => True) (fun a b : Fin 3 => a ≠ b) 1 ^ 3) = 6 := by
  decide +kernel

theorem ring_odd_moment :
    Matrix.trace (ringMat (fun _ _ : Fin 3 => True) (fun a b : Fin 3 => a ≠ b) 2 ^ 3) = 36 := by
  decide +kernel

theorem pxp_denominator : (T0 (fun a b : Bool => ¬ (a = true ∧ b = true))).charpolyRev =
    1 - Polynomial.X - Polynomial.X ^ 2 := by
  rw [Matrix.charpolyRev, ← Matrix.det_reindex_self finTwoEquiv.symm, Matrix.det_fin_two]
  simp [T0, finTwoEquiv]
  ring

end APEX.Transfer.Universal

