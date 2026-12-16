# arXiv submission draft (NOT submitted)

- Primary category (proposed): math-ph. Cross-lists: gr-qc, hep-th, quant-ph. (math-ph fits the exact, proof-based results; endorsement rules for math-ph follow Physics.)
- MSC (proposed): 81T20, 11P82, 58J50, 03B35.
- Title: Exact distinguishability capacities of squashed three-spheres, sharp Bekenstein-type constants on the Einstein static universe, and a universal state-counting law, with machine-checked proofs
- Authors: Andrei Preece, Boris Batenin
- Comments: REVTeX 4.2; Lean 4 proofs at https://github.com/FBS3R/FBS3R-Research-Archive (branch research/fbs3r-apex, APEX/ResearchNotes/2026_12_15_W060_Berger_Capacity).
- Abstract:

We count field degrees of freedom and quantum states on compact three-sphere geometries exactly and verify every counting theorem in the Lean 4 proof assistant. (i) The band-limited scalar capacity of Berger spheres is nondecreasing in the fibre squashing and collapses exactly to the capacity of the base S^2(R/2) once the fibre falls below the grain (volume-to-area transition). (ii) For the conformal scalar on the Einstein static universe S^3_R x R, the number F(n) of Fock states with energy at most n hbar c/R satisfies F(n)^4 <= 61^n for every ultraviolet cutoff, with equality at n=4; the optimal constant is ln(61)/4, i.e. S <= 0.1636 x 2 pi E R/(hbar c). (iii) For the Maxwell field, F(n)^6 <= 660^n with equality at n=6; the optimal constant is ln(660)/6. (iv) Any free bosonic field with at most D k^2 modes at frequency k omega_0 has at most (4D)^n Fock states with energy at most n hbar omega_0; the optimal constant kappa(D) of this class is determined for every D, with kappa(D) = ln(D+1) for all D >= 7. The scalar, Berger, Dirac and Maxwell spectra used as input are derived in Lean (Mathlib) from explicit operator formulas in the left-invariant frame of SU(2); only their identification with the Riemannian operators lies outside the formal proof. All Lean statements use only the standard axioms. We state which ingredients are classical, which statements are new as far as our literature search found, and which are physical interpretation.

Status: prepared only. Submission needs the authors' explicit approval, an arXiv endorsement (none yet; see ENDORSEMENT_REQUEST.md). A preprint PDF is built from make_preprint.py; the REVTeX source itself needs a local TeX with revtex4-2.
