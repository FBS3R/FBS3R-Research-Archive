# Scientific pre-submission audit
Status: source inspected; no fresh Lean execution or LaTeX compilation in preparation session. The exact supplied independent_check.py (Git blob e4a946f1da1a06655d2c5985526e5d5ddf814e46) was executed in a separate Python environment with PASS: all finite sharp inequalities, rational product/tail arithmetic, sampled Berger identities, F(0..19), 33122 and numerical constants. See ARITHMETIC_CHECK_LOG.txt. This is not a Lean replay.

## Corrected in manuscript
1. Hard energy cutoff E_max, not an arbitrary smaller actual energy or unrestricted mean-energy ensemble. Set n=floor(E_max R/(hbar c)); S=log dimension. Distinguish bit-energy budget from erasure cost and from the sharp integer-bit constant.
2. The Lean Berger theorem uses rational a/d and integer L; real-parameter statements follow by direct finite indicator comparison, not kernel formalization.
3. The sufficient collapse condition alpha>X is not necessary. From k>=1, |k-2j|>=1 and the k=1 modes, exact base-only threshold is X<3+alpha. The refinement is analytic, not Lean-checked; equality is admitted at the cutoff.
4. Two upper bounds on orthogonal transitions and bits imply no upper bound on their actual ratio. Removed the unsupported ratio assertion; autonomous dynamics with conserved energy specified.
5. Positive-frequency assumption added to the analytic product formula; zero frequency would cause division by zero. Large-N bound explicitly extends by monotonicity to N<20.
6. Added Lauret, Bull. Lond. Math. Soc. 51, 49–69 (2019), DOI 10.1112/blms.12213, for the known Berger spectrum. The geometric capacity statements are elementary consequences of known spectrum; do not claim new spectral geometry.
7. Disclosed source-reported vs freshly replayed formal verification and AI use; added data/code availability.

## Referee tasks
- Check spectrum normalization and multiplicities against published literature.
- Verify correspondence of occupation recursion to cumulative Fock-space dimension, vacuum subtraction and cutoff.
- Replay Lean and inspect axiom closure; the 13 mapped declarations include both central theorems and auxiliaries.
- Verify tail bound and finite table. Determine whether sharp constant ln(61)/4 or an equivalent inequality already appears in partition/CFT literature (limited search only, no priority certification).
- Assess novelty, scope and journal fit; no proof of a universal Bekenstein bound, quantum gravity or a physical computer design is claimed.
- Verify citations including W060 DOI, review author metadata, license and declarations; compile and visually inspect PDFs. Do not send before author approval and successful replay.
