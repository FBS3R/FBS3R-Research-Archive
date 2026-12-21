# Quantum speed limit for N equally spaced orthogonal states (REVTeX draft)

Draft, 2026-12-21. **Not submitted or deposited anywhere**; deposit/submission is the authors' decision.

- `nstate_speed_limit.tex` — REVTeX 4.2 (`aps,pra,reprint`), self-contained bibliography.
- Main result: if a pure state passes through N mutually orthogonal states at equal steps τ
  (any spectrum, H ≥ 0), then τ⟨E⟩ ≥ πħ(N−1)/N; sharp (clock state). Sustained orthogonal-step
  rate ≤ 2⟨E⟩/h asymptotically.
- Lean: `APEX/Lean/APEX/Quantum/VaalerProof.lean` (APEX-QI-10, `nstep_speed_limit`),
  `CyclicSpeedLimit.lean` (APEX-QI-8), `SpeedLimit.lean` (APEX-QI-6). Standard axioms only.
- Numerics: `APEX/Audit/scripts/ml_nstep_certificates.py`; independent LP check (scipy linprog,
  N = 2..8, grid of 6001 points on [0, 4π]) reproduces π(N−1)/N with the clock state as minimizer.
- Evidence tiers in the text: [K] Lean-checked, [A] analytic only (equality case), [N] numerics, [L] literature.
- Novelty (honest): the physics theorem for general spectra was not found in the literature
  (Margolus–Levitin 1998 prove the cyclic/commensurate case; Valdés-Hernández–Sevilla 2020,
  Sevilla–Valdés-Hernández–Barrios 2021, Khorasani–Tanhayi–Pirmoradian 2021 treat special cases
  or numerics). The extremal certificate is Vaaler's 1985 sawtooth minorant (classical). A finite
  proof of the needed inequality (roots of unity + convexity of −a cot a) was not found in the
  literature, but may exist.
- No LaTeX compiler in the build container: the file was checked for balanced environments only.
