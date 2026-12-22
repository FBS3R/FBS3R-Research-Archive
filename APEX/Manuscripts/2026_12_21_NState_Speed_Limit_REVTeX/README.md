# Quantum speed limit for N equally spaced orthogonal states (REVTeX)

Version 1, 2026-12-22. Published by the authors on Zenodo: https://doi.org/10.5281/zenodo.25538209
(citation data in `CITATION.cff` and `cite.bib`). `nstate_speed_limit.tex` is identical to the deposited source.
All versions: https://doi.org/10.5281/zenodo.25538208. The author order in the citation data follows the
Zenodo record (Batenin, Preece); the PDF lists Preece, Batenin, by the authors' decision.

- `nstate_speed_limit.tex` — REVTeX 4.2 (`aps,pra,reprint`), self-contained bibliography.
- Main result: if a pure state passes through N mutually orthogonal states at equal steps τ
  (any self-adjoint H ≥ 0; discrete, infinite or continuous spectrum), then
  τ⟨E⟩ ≥ πħ(N−1)/N, with equality exactly for the clock distribution of energies.
- Lean: `NStepMeasure.lean` (APEX-QI-11: any spectral measure, equality case),
  `VaalerProof.lean` (APEX-QI-10: certificate, finite sums), `CyclicSpeedLimit.lean` (APEX-QI-8),
  `SpeedLimit.lean` (APEX-QI-6), all in `APEX/Lean/APEX/Quantum/`. Standard axioms only.
- Numerics: `APEX/Audit/scripts/ml_nstep_certificates.py`; independent LP check for N = 2..8.
- Evidence tiers in the text: [K] Lean-checked, [A] analytic only (mixed-state remark), [N] numerics.
- **Novelty.** The bound itself is NOT new as a statement: Margolus–Levitin 1998 prove it for closed
  cycles, and Margolus (arXiv:1109.4994, arXiv:2111.00297) states it for a portion of an arbitrary
  evolution, with a sketch and numerical optimization. What we claim is a complete proof for equal
  steps and arbitrary spectra, the equality case, and the Lean verification; we found no earlier
  complete proof. The certificate is Vaaler's 1985 sawtooth minorant (classical). A finite proof of
  the needed inequality was not found in the literature, but may exist.
- Compiled with REVTeX 4.2: 4 pages, no errors or undefined references.
