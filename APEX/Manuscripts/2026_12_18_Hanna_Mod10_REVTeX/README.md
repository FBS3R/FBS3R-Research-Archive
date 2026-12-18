# Two congruences of Hanna modulo 10 (APEX-PXP-19, APEX-PXP-20)

REVTeX 4.2 source `hanna_mod10.tex` (PRE style). LaTeX only; compile with any TeX Live that has revtex4-2.

* OEIS A185071 (e.g.f. (cos x cosh x - sin x sinh x)^(-1/2)): a(n) == 1 (mod 10) for all n. [K]
* OEIS A227051 (e.g.f. 1/(cos x - sin x sinh x)): a(n) == 3 (mod 10) for all n >= 1 (Hanna's conjecture). [K]
* A185071 mod every odd m: g == f^((m-1)/2) and eventually periodic. [K]
* Mod an odd prime p, A185071 and A227051 have period dividing (p-1)/2 or (p^2-1)/2 from n = 1 on (Frobenius derivation, APEX-PXP-22). [K]; sharpness [N].

Lean: `APEX/Lean/APEX/PXP/HannaSqrt.lean` (registry APEX-PXP-19, -20), `FrobeniusPeriod.lean` (APEX-PXP-22) and
`APEX/Lean/APEX/PXP/BalaStirling.lean` (APEX-PXP-21: independent formalization of a result already
proved by others; not claimed as new). Lean 4.36.0, Mathlib v4.36.0, standard axioms only.

`checks/hanna_checks.py`: numerical checks (data, mod-10 statements, periods); not part of the proof.
