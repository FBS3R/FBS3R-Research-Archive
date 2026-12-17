# Modular periodicity of ultimately periodic descent signatures (APEX-PXP-16/17/18)

REVTeX 4.2 source `descent_periodicity.tex` (PRE style). LaTeX only; compile with any TeX Live that has revtex4-2.

Evidence tiers in the text: [K] kernel-checked (Lean 4.36.0, Mathlib v4.36.0, standard axioms only),
[A] analytic proof in the paper, [N] numerical, [L] literature.

Lean: `APEX/Lean/APEX/PXP/DescentSignature.lean` (new: Hurwitz ring, recognizable subring,
matrix quotient theorem, descent-signature theorem), `HurwitzPeriodicity.lean`, `BalaHurwitzBridge.lean`,
`TwoUpTwoDownPeriod.lean`, `TwoUpTwoDownSpectralPeriod.lean`, `SpectralDivisibility.lean`,
`FiniteSpectralPeriod.lean` (from PRs 22, 24, 25). Registry: APEX-PXP-16, -17, -18.

Numerical checks (scripts not part of the proof): least periods of A131454 mod p for all odd p < 140
and mod 9, 27, 81, 25, 125, 49, 121, 169, 289, 361 equal the bounds of Thm. 4(iii); recurrence (2)
matches brute-force enumeration in 480 cases.
