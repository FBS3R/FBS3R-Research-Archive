# APEX: exact inverse inference, minimax design and curvature (2026-12-08)

Three full working manuscripts, authorized for the public research archive. Their LaTeX source bytes match the prepared drafts exactly. Author list and AI disclosure remain to be confirmed before external submission. No new observational claim or global scientific priority is asserted.

## APEX-2026-12-08-01

[Sharp six-observation certificates for bounded-error inversion of a saturating response with uncertain inputs](01_epoch_inverse.tex)

Exact interval projection and optimal six-observation support are analytical; Lean checks elimination identities, rational deletion witnesses and strict-width conflicts. Complete global Helly/support theorem not formalized.

## APEX-2026-12-08-02

[Exact minimax design for three calibrated saturating-response measurements under bounded heteroscedastic errors](02_epoch_design.tex)

R29–R32 rational identities, strict branch domination and generated lower-envelope exclusion checked; general real minimax and heterogeneous crossover theorem analytical.

## APEX-2026-12-08-03

[Sharp curvature intervals for the principal-branch FLRW distance-sum rule with uncertain leg distances](03_flrw_curvature.tex)

R31 rational branch equivalence, fixed-leg monotonicity and sharp one-leg inequalities checked; two-leg joint extremum theorem analytical, floor and joint-box Lean candidates pending.

## Reproduce

Run `python3 verify_exact.py` (standard library only). [verification.log](verification.log) is the recorded exact-arithmetic run, not a new Lean replay. `sha256sum -c SHA256SUMS.txt` checks the stored source and evidence files. Compile each self-contained source with `latexmk -pdf <filename>.tex`. Local PDF renderings already exist; their binary copies have not yet been added to GitHub. Do not mark the PDF upload complete until verified readback of the actual binaries. Local rendering hashes appear in the [central machine-readable catalog](../../../MANUSCRIPT_CATALOG.json). A regenerated PDF may differ at the byte level due to toolchain or metadata; identify it as a new build and record its actual hash.

## Formal scope

Pinned Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The original source tables link to private project evidence, some of which is conditional or preliminary. No additional private code, credential, service diagnostic or signing material is published in this package. The full primary theorems have not all been formalized. Read each manuscript's verification and limitation section before using it as a result.

[Unified manuscript catalog](../../../MANUSCRIPT_CATALOG.md)
