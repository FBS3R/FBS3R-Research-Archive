# Family 381: two conditional quantitative notes (2026-12-12)

**Status: analytic technical notes, not peer-reviewed; eight Lean theorem candidates, no fresh kernel execution.** Not a new proof of the smooth four-dimensional Poincaré conjecture or a verification of all six papers. The notes give elementary consequences of the cited polynomial degree and scalar-defect identities.

- [Finite-window manuscript](finite-window.md) and [Lean candidate](FiniteWindow.lean)
- [Charge-gap manuscript](charge-gap.md) and [Lean candidate](ChargeGap.lean)
- [Exact rational regression](verify.py) and [observed results](EXACT_REPLAY.txt)
- [Pinned upstream source](https://github.com/openai/math/tree/231fff3d84657fd4e36282e32c099d048bbe6b68), in particular polynomial monopole degrees D-intro.tex and D-thm.tex.
- [Independent upstream existence-proof verification by Andrew Sutherland, MIT](https://math.mit.edu/~drew/exotic4sphere/). It does not certify the full geometric premises of these notes.

Run `python3 verify.py`. For Lean use an isolated Mathlib project, pin Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842, and run `lake env lean -DwarningAsError=true FiniteWindow.lean` and the same for ChargeGap.lean. Preserve source hashes, toolchain, exact types and transitive axiom lists. Only propext, Classical.choice, Quot.sound allowed. Formal polynomial-degree and gauge-theoretic bridges are outstanding. No claim that these commands have been executed. AI-assisted research notes with attribution to upstream authors; no personal authorship assigned. No journal submission or DOI.
