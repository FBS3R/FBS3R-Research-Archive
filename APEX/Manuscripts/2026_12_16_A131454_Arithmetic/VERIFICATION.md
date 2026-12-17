# Verification record — 2026-12-16

## Checked evidence (not just green status)

- Universal theorem: head 71ea57c3181757c35c8723659aaf65646e30907f.
  Actions run https://github.com/FBS3R/FBS3R-Research-Archive/actions/runs/49923494128/job/153868230677
  Checkout: 851037f merge of that head into 161bab4d334dce4a3057d965af077931eea5cd1d.
  Log 22:43:39 UTC: Built APEX.PXP.HurwitzPeriodicity (3.5s).
  #print axioms for hmul_choose, hpow_modulus, tensorModel,
  universal_hurwitz_periodicity, modular_quotient_exists, and
  integer_hurwitz_quotient_periodic reports only standard Lean axioms;
  shift_hpow uses propext and Quot.sound. Gate: 1384 registered targets,
  standard axioms only, sources clean. The new universal targets were
  printed in the module build itself, not included in that registry count.
- Independent Claude APEX-PXP-15: merged PR #23,
  head 872742a026d173409704b13fe748e2c355585b23.
  Actions job https://github.com/FBS3R/FBS3R-Research-Archive/actions/runs/49924498459/job/153871771108
  Log 22:49:17 UTC: Built APEX.PXP.TwoUpTwoDown (3.5s).
  At 22:49:29 UTC, bala_mod_1000, chainCount_even and pxp_even_mod_1000
  use [propext, Classical.choice, Quot.sound].
  Gate: 1410 registered targets, standard axioms only, sources clean.
- Manuscript: hurwitz_periodicity.tex, public research preprint source.
  Separate commits, not a unified end-to-end certified integration.
  The manuscript is not peer reviewed and has no DOI; TeX compilation
  not yet verified.

## Other agent results reviewed by commit/PR metadata

- PR #21 / 3c0f6d905693715a0f7b5b3f73624acb3e41811f:
  scalar Fock count log F <= (4/3)(pi^4/15)^(1/4) n^(3/4);
  gravitational X^(3/2) corollary assumes an energy bound, not a
  theorem of quantum gravity.
- PR #20 / adcc93ee2cad5794d4b04e24a233d3a6bfc1a1ad:
  free photon + Dirac Fock count F(n)^8 <= 422^n, equality at n=8.
  Free, noninteracting model only.
- PR #18: sharp Dirac F(n)^3 <= 9^n; PR #12 Maxwell F(n)^6 <= 660^n.
- PR #13: exact Berger capacity threshold and frame geometry; revised
  1.35 assertion is a ratio of upper ceilings, not a statewise bound.
- PR #17: Zeckendorf height comparable to log_phi up to O(1);
  not a Collatz proof.
- PR #14 / #16: explicit self-audit; false central spectral equivalence
  in prior RH manuscript, conditional Collatz descent. No Millennium
  problem solved by these claims. PR #15 is Sophie Germain's known theorem,
  not a new Fermat theorem.
- Priority selection: A131454 + Hurwitz quotient paper is a separate
  research candidate; S3 sharp free-field counting merits a revised
  existing manuscript. No worldwide priority asserted.

## Literature boundary

Alecci, Barbero, Murru, DOI 10.1007/s11587-023-00826-5 (online 2023)
already establishes closure of recurrent sequences under Hurwitz product.
The general quotient theorem follows from this closure plus the
finite-characteristic power identity and finite-state argument.
Do not claim the product algebra as new; worldwide priority of the quotient
statement and the A131454 application remains open to literature review.

## Remaining integration

Use fresh base from merged PR #23; preserve the verified universal module,
remove or quarantine the uncompiled redundant mod-125 prototype, register
only checked targets, rebuild, and add the application of the universal
theorem to the actual OEIS EGF and the explicit period bounds in Lean.
Do not use a green CI result from an unrelated SHA as certification.
