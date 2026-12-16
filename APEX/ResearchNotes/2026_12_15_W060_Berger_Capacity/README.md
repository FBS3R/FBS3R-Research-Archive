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

## 3. Physical limits of computation on S³ (energy cost of a bit)

`FockBekenstein.lean` (core Lean, same check script; SHA-256 in `SHA256SUMS.txt`).

Physical input (KNOWN; derived in the Mathlib package, see "Spectral input" below): the conformally
coupled scalar on the Einstein static universe S³_R × ℝ has frequencies ω_k = k c/R with degeneracy k²
(Birrell–Davies §5.2).
`fock (modes N) n` counts Fock states (occupation vectors) with energy ≤ n ħc/R, cut-off k ≤ N.
Its values 1, 2, 7, 21, 61, 162, 428, 1077 are the partial sums of OEIS A023871 (the Euler transform of
the squares, Π(1−x^k)^{−k²}). This checks that the definition counts the right thing.

| Lean theorem | Statement |
|---|---|
| `fock_conformal_le` | For every cut-off N and every n: #{states with E ≤ n ħc/R} ≤ 4ⁿ. |
| `bits_le_twice_energy` | If 2ᵇ distinct states fit under E = n ħc/R, then b ≤ 2n. Every stored bit costs at least ħc/(2R). |

Consequences and comparison:
- S = ln(#states) ≤ (ln 4)·ER/(ħc) ≈ 0.22 × 2πER/(ħc). Bekenstein's S ≤ 2πER/(ħc) holds here with a
  constant about 4.5 times smaller, uniformly in the cut-off (the grain).
- **Sharp constant (proved, Part II of the file):** `fock_sharp`: F(n)⁴ ≤ 61ⁿ for every n and every
  cut-off N. `fock_four`: F(4) = 61 for every N ≥ 4. Hence, exactly,
  sup_n ln F(n)/n = ln 61 / 4 ≈ 1.0277, i.e. S ≤ (ln 61/4)·ER/(ħc) ≈ 0.1636 · 2πER/(ħc), and the
  constant cannot be improved. Proof:
  (1) generating-function bound on the 2870 modes with k ≤ 20:
      F_low(n) ≤ Π_{k≤20}(1−2^{−k})^{−k²}·2ⁿ ≤ 647.1·2ⁿ. The product is checked as exact integers by the kernel.
  (2) all modes with k > 20 are peeled off with the last-quantum recursion, using the closed form
      Σ_{k=21}^{n} k²2^{n−k} = 486·2^{n−20} − n² − 4n − 6. This gives F(n) ≤ 647.8·2ⁿ uniformly in N, and
      therefore F⁴ ≤ 61ⁿ for n ≥ 20.
  (3) n ≤ 19: exact values from a dynamic programme (`compRow`) that is proved equal to `fock`
      (`compRow_correct`) and evaluated by the kernel (`decide +kernel`, about 20 s; no `native_decide`).
- Axioms: `fock_sharp` uses `propext`, `Classical.choice`, `Quot.sound`; `fock_four` uses `propext`, `Quot.sound`.
- Margolus–Levitin (physics input): with E = n ħc/R, at most 2E t/(πħ) orthogonal transitions occur
  in time t. Over W060's causal-integration time t_coh = πR/c this gives **≤ 2n operations**, while
  the memory is **≤ 2n bits** (theorem above; the sharp form gives ≤ 1.48n bits). Within one light-crossing time, an S³ field computer
  can make no more orthogonal steps than it has bits. This is a Lloyd-type ("ultimate laptop")
  balance specialised to the S³ carrier.

Honest limits:
- Bekenstein bounds for CFTs on S³ × ℝ are well studied: Verlinde, hep-th/0008140; Kutasov–Larsen;
  hep-th/0606186. Those works mostly use thermal or asymptotic partition functions, and "R" for a
  closed universe is a convention there.
- What appears to be new is only the explicit, microcanonical, cut-off-uniform inequality and its
  exact optimal constant ln 61/4 for this system, with kernel proofs. OEIS A023871 gives
  asymptotics (Kotesovec) but no uniform exponential bound. The proofs are elementary (last-quantum
  recursion, a truncated generating function, closed-form tail sums, finite exact computation).
- Free conformal scalar only. Interactions, other fields, gravity backreaction and the
  "computronium" engineering question are not addressed.

## 4. Universal law (Part III of `FockBekenstein.lean`)

| Lean theorem | Statement |
|---|---|
| `fock_universal` | Any mode list with at most D·k² modes at each integer frequency k ≥ 1 has at most (4D)ⁿ Fock states with energy ≤ n. This holds for any field content, geometry or cut-off. |
| `fock_lower` | Lowering frequencies (keeping them ≥ 1) never decreases the count. A real spectrum can therefore be rounded down to integer multiples of ω₀. |

Applications (the spectra are physics input): conformal scalar on S³ (D = 1, units ħc/R);
Maxwell field (degeneracy 2(k²−1), D = 2); a Weyl or Dirac fermion in units ħc/(2R), where the
degeneracy is ≤ m² at m = 2k+3, so D = 1 (Pauli exclusion only lowers the count). Field content
adds: D_total = Σ D_i. On any closed 3-manifold with spectral gap ≥ ω₀ and
#{modes with kω₀ ≤ ω < (k+1)ω₀} ≤ D k², the entropy obeys S ≤ ln(4D)·E/(ħω₀).

## 5. End-to-end formalization and optimal constants (Parts IV–VIII of `FockBekenstein.lean`)

- `mem_vecs`, `nodup_vecs` and `length_vecs` show that `fock` is literally the number of occupation vectors.
  `fock_gf` is the generating-function identity.
- `fock_swap`, `fock_dominated` and `class_dominated` show that the count depends only on the multiset of
  frequencies, and that the extremal list dominates its class.
- `sharp_generic` combined with `kappa_1` … `kappa_9` gives the exact optimal constant κ(D) for D ≤ 9:
  ln61/4; ½ln14, ½ln22, ½ln31, ½ln41, ½ln52; ln8, ln9, ln10.
- `fock_energy` (energy identity n·F(n) = Σ_{m<n} F(m) + Σ_{g∈L} Σ_{j≥1, jg≤n} g·F(n−jg), every list)
  and `fock_class_le` / `kappa_ge7` give κ(D) = ln(D+1) for **every** D ≥ 7 (symbolic D, no certificates):
  F_L(n) ≤ (D+1)ⁿ for every list with ≤ D·k² modes at frequency k, equality at n = 1.
  The threshold D = 7 is forced at n = 2 (7D² ≤ D³).
- `conformal_scalar_end_to_end` gives the full chain in one statement. `maxwell_bound` gives F² ≤ 14ⁿ.
- Maxwell field, sharp: `maxwell_sharp` F(n)⁶ ≤ 660ⁿ for every cut-off, `maxwell_six` F(6) = 660,
  `maxwell_end_to_end` (enumeration + count + bound). Optimal constant ln660/6 ≈ 1.0820. Small energies
  n ≤ 26 are evaluated by the kernel in 26 stages (`compRow_append`, `mxrow_0` … `mxrow_26`).
  `dirac_bound` gives F⁴ ≤ 61ⁿ, with Pauli exclusion handled by `fockF_le_fock`.
- Dirac field with Pauli exclusion, sharp (2026-12-16): `dirac_sharp` F(n)³ ≤ 9ⁿ for every cut-off
  (energy unit ħc/(2R)), `dirac_three` F(3) = 9, `dirac_end_to_end` (0/1 occupation vectors, no
  repetitions, count, bound). Optimal constant ln9/3 per ħc/(2R), i.e. S ≤ (2/3)ln9 · ER/ħc ≈
  0.2331 × 2πER/ħc. Method: product bound at ratio 4/7 (`fockF_prod_bound`, certificate
  `dl_const`), geometric tail for levels k ≥ 13 (`dtail`), uniform bound `dirac_pow`, and a verified
  fermionic dynamic programme for n ≤ 27 (`rowF_correct`, `drow_1` … `drow_13`).
- Free QED (photons + Dirac fermions together), sharp (2026-12-16): `qed_sharp` F(n)⁸ ≤ 422ⁿ for all
  cut-offs (unit ħc/(2R)), `qed_eight_all` F(8) = 422, `qed_end_to_end` (pairs of photon and 0/1
  fermion occupation vectors, no repetitions, count, bound). S ≤ (ln422/4)·ER/ħc ≈ 0.2405 × 2πER/ħc.
  General composite-system tools: `fockQ` (bosonic modes over any base count), `fockQ_sum`
  (composite count = Σ_v b(n − E(v))), `fockQ_prod_bound`, `fockQ_peelB`, `fockQ_peelF`,
  `compRowFrom_correct`.
- Sub-extensive law and gravitational bound (2026-12-16, Mathlib package, `APEX/Lean/APEX/S3/SubExtensive.lean`):
  `APEX.S3.SubExt.fock_le_exp` F_N(n) ≤ exp(ns + π⁴/(45s³)) for every s > 0 and every cut-off N;
  `fock_le_three_quarter` ln F ≤ (4/3)(π⁴/15)^{1/4} n^{3/4} ≈ 2.1285 n^{3/4} (Rankin trick, Lazarević
  inequality x³cosh x ≤ sinh³x proved from power series, ζ(4) = π⁴/90 from Mathlib);
  `fock_le_planck`: if the energy obeys the Einstein-static-universe bound n ≤ (3π/4)(R/l_P)² (a
  hypothesis, not derived), then S ≤ 4.05 (R/l_P)^{3/2}. The X^{3/2} scaling is the known heuristic of
  't Hooft (1993) and Cohen–Kaplan–Nelson (1999); new here is the explicit, cut-off-uniform,
  machine-checked inequality. No quantization of gravity is involved.
- Spectral input, all four spectra derived in the Mathlib APEX package (standard axioms only):
  scalar `APEX.S3.SpectrumS3.scalar_spectrum_S3` (dim (k+1)², eigenvalue −k(k+2), L²(S³)-orthogonality
  for the surface measure, density); Berger `APEX.S3.Berger.berger_eigen` / `berger_multiplicity`;
  Dirac `APEX.S3.Dirac.dirac_spectrum` / `dirac_degeneracy` (±(n+3/2), multiplicity (n+1)(n+2) each);
  Maxwell `APEX.S3.Maxwell.maxwell_spectrum` / `maxwell_degeneracy` (frequency n ≥ 2, 2(n²−1) transverse
  modes; curl∘grad = 0, div∘curl = 0). The operators are explicit formulas in the left-invariant SU(2)
  frame; their identification with the Riemannian Laplace–Beltrami, spin-Dirac and ∗d operators is a
  textbook fact that Mathlib cannot yet state (no manifold Laplacian, spin structures or forms).
- Full check: about 6.5 min (`check.sh`). All 48 printed theorems use only propext, Quot.sound and
  Classical.choice.

- Exact collapse threshold (2026-12-16): `cap_collapse_iff` — cap = P² **iff** L < 3d + a, i.e. iff
  t⁻² + 2 > R²/ε² (the lowest fibre-excited eigenvalue (2 + t⁻²)/R² lies above the grain); otherwise
  cap ≥ P² + 4. `cap_collapse` (a > L) is the sufficient special case.
- Frame geometry (Mathlib, `APEX.S3.Frame.*`): both SU(2) frames are orthonormal Killing frames of S³,
  commute, and give the Berger frame identity.
