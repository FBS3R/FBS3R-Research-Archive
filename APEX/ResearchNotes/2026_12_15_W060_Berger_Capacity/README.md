# W060 extension: distinguishability capacity of Berger spheres (OP3 / OP4)

Date: 2026-12-15. Source work: W060, *Information as Dependently Reconstructible
Distinguishability: Carriers, Invariance Theorems and Operational Capacity on Compact S³
Geometry* (Zenodo DOI 10.5281/zenodo.21157317, 2026-07-03; TeX in `All Preprints/2026_07_02_Information_as_…`).

Lean: `BergerCapacity.lean`, Lean 4.36.0 **core only** (no Mathlib, no Lake), no `sorry`,
no `native_decide`, no custom axioms. `check.sh` runs the kernel check and `#print axioms`
(result: `propext`, `Quot.sound`, and `Classical.choice` for three of the five theorems).
SHA-256 of the Lean file: `a3d4e0a1f6e7f05066f27c8764300b7623c3980669eb5a46d1c52463c4557484`.

## 1. Audit of the record itself

| W060 item | Status |
|---|---|
| Thm 2.3 invariance of D_k = rank H̃_k under homotopy equivalence; Cor 2.4; Prop 2.5, 2.6 | KNOWN (textbook homology, Hatcher). Correct as stated. Not formalised (singular homology functoriality/suspension not available in core Lean). |
| Thm 3.2 suspension shifts D_k, D(ΣX) = D(X) | KNOWN, correct for nonempty X. |
| Thm 4.2 capacity of round S³_R: M = ⌊√(1+R²/ε²)⌋, N = M(M+1)(2M+1)/6 | Arithmetic correct; re-proved here as `cap_round` from the mode count (previously B33). Spectrum k(k+2)/R², mult. (k+1)², is classical input. |
| Weyl check N ~ (R/ε)³/3, sanity values N = 1, 5 | Correct (`example`s in the Lean file). |
| Postulates, Landauer anchor, Planck grain, interpretive layer | Physical/interpretive. Not mathematically decidable; no Lean content. |

No errors were found in W060's mathematics. Its mathematical core is known results;
the new content has to come from the open problems.

## 2. New results (OP3 capacity under Berger deformation; OP4 volume vs area)

Spectral input (KNOWN; Tanno, Tohoku Math. J. 31 (1979); Bettiol–Piccione, Calc. Var. 47 (2013)):
on the Berger sphere S³_{R,t} (Hopf fibres scaled by t, base S²(R/2) fixed), the scalar Laplacian
has eigenvalues [k(k+2) + (t⁻²−1)(k−2j)²]/R², 0 ≤ j ≤ k, each with multiplicity k+1.
For t ≤ 1 write t⁻²−1 = a/d and L = ⌊d R²/ε²⌋. Then N_ε(S³_{R,t}) = `cap d a L` exactly.
The spectrum is taken as input. It is **not** formalised.

| Lean theorem | Statement |
|---|---|
| `capK_stable` | The degree cut-off L+1 is exact (no modes lost). |
| `cap_antitone` | N_ε(S³_{R,t}) is non-decreasing in t ∈ (0,1]: squashing the fibre never adds capacity. |
| `cap_round` | t = 1 recovers W060 Thm 4.2: 6N = M(M+1)(2M+1). |
| `cap_collapse` | If t⁻²−1 > R²/ε² (fibre below the grain), N = P², P = #{l : 4l(l+1) ≤ R²/ε²}. This is exactly the capacity of the base S²(R/2). |
| `cap_sandwich` | For every t ≤ 1: P² ≤ N_ε(S³_{R,t}) ≤ M(M+1)(2M+1)/6. |

Numerical picture (Python, independent count, R²/ε² = 10⁴): while the fibre is above the
grain, N ≈ t·(R/ε)³/3 (Weyl, volume 2π²R³t). Example: t = 0.1 gives N = 33 122 vs Weyl 33 333.
Once t < ε/√(R²+ε²), N = 2 500 ≈ (R/2ε)², i.e. area scaling.

**Answer to OP4 in this model.** Volume scaling (R/ε)³ degrades to area scaling (R/2ε)²
dynamically, exactly when the Hopf fibre shrinks below the grain. Honest limits:
(i) this is ordinary Kaluza–Klein dimensional reduction. Convergence of the spectrum of
collapsing Berger spheres to the base spectrum is classical (Fukaya-type collapse).
(ii) The resulting count is A_base/(4πε²), not the Bekenstein–Hawking A/(4ℓ_P²). It is a
different area and a different constant, so this does **not** reconcile mode counting with
gravitational entropy bounds.
(iii) t > 1 (a < 0) is not covered.

**Novelty classification.**
- (a) Known: everything in Section 1; the Berger spectrum; collapse of spectra.
- (b) Plausibly new, small and elementary: the exact capacity statements above
  (monotonicity, exact collapse threshold t⁻²−1 > R²/ε², the sandwich) in this
  capacity/grain formulation, with kernel proofs. A literature search found the
  ingredients but not these statements. That is not proof that nobody has written them.
- (c) Not decidable by mathematics: the physical identification ε = ℓ_P and the claim
  that physical information "is" this capacity.
