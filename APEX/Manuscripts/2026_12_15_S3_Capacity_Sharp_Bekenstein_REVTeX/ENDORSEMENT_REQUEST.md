# arXiv endorsement: how it works, candidates and a draft e-mail

## How endorsement works (arXiv, checked 2026-12-16)

1. Register an arXiv account at arxiv.org. Any e-mail address works, including web.de. An
   institutional address is not required. Without one, the account only needs a personal
   endorsement.
2. Start a new submission and choose the primary category **math-ph** (Mathematical Physics).
   Under the December 2025 policy, math-ph follows the Physics endorsement rules. arXiv then
   shows that endorsement is needed and gives an **endorsement code** (six characters) and a
   link.
3. Send that code to one established arXiv author who has endorsement rights in math-ph (or
   gr-qc, if you choose gr-qc as the primary category). The endorser enters the code on
   arxiv.org. arXiv staff cannot endorse. One endorsement is enough.
4. An endorsement only says the paper is appropriate for the category. It is not a review.
   Endorsers decline many cold requests, so write briefly, attach the PDF, and link the proofs.

The Zenodo record (DOI) should exist first, so the e-mail can cite a permanent link.

## Candidate endorsers (all found through the literature search for this paper)

Take the e-mail address from each person's institutional web page or from their latest arXiv
paper. Do not guess addresses. Write to one person at a time, and wait about a week before
writing to the next.

| # | Person | Why relevant | Likely category |
|---|--------|--------------|-----------------|
| 1 | Joseph Tooby-Smith (Reykjavik University) | Leads PhysLean, the formalization of physics in Lean 4 (e.g. "Digitalizing Wick's theorem", arXiv:2505.07939). The closest match for a Lean-verified physics paper. | hep-th |
| 2 | Gerardo Morsella (University of Rome Tor Vergata) | Co-author of "Bekenstein's bound for wave packets", arXiv:2602.03606 (2026, primary math-ph). | math-ph |
| 3 | Stefan Hollands (Leipzig University) | Same paper; works on entropy bounds and QFT in curved spacetime. | math-ph, gr-qc |
| 4 | Joyce C. Myers | "Bekenstein entropy bound for weakly-coupled field theories on a 3-sphere", JHEP 06 (2012) 047. This is the closest prior work, and the paper cites it. Check her current affiliation before writing. | hep-th |
| 5 | Don N. Page (University of Alberta) | "The Bekenstein Bound", arXiv:1804.10623; long record on entropy bounds. | gr-qc, hep-th |

If the endorser's category differs from the one you chose, arXiv shows whether they can
endorse. In that case choose the primary category they can endorse (math-ph, gr-qc or hep-th),
and add the others as cross-lists.

## Draft e-mail (English; fill in the bracketed parts)

Subject: arXiv endorsement request (math-ph): sharp Bekenstein-type constants on S^3, proofs verified in Lean 4

Dear Dr. [Name],

We are two independent researchers in Berlin and are submitting our first paper to arXiv.
We would be grateful if you would consider endorsing it for math-ph. Your work on [the
Bekenstein bound / formalizing physics in Lean] is the closest to ours that we found.

The paper counts the Fock states of free fields on the Einstein static universe exactly, with
no cutoff dependence. For the conformal scalar, the number of states with energy at most
n hbar c/R satisfies F(n)^4 <= 61^n, with equality at n = 4. For the Maxwell field,
F(n)^6 <= 660^n, with equality at n = 6. For the Dirac field with Pauli exclusion
(unit hbar c/2R), F(n)^3 <= 9^n, with equality at n = 3. For free QED, photons and
electrons together, F(n)^8 <= 422^n, with equality at n = 8. These are the optimal constants of a microcanonical
Bekenstein-type bound. We also determine the optimal constant for every field whose
degeneracy grows at most like D k^2, and the exact scalar capacity of Berger spheres.
At large energy we prove the sub-extensive bound ln F <= 2.1285 n^(3/4) for every cut-off,
which under the Einstein static universe energy bound gives S <= 4.05 (R/l_P)^(3/2).
All counting theorems, and the scalar, Berger, Dirac and Maxwell spectra on S^3 that they use,
are proved in Lean 4. The axiom check prints only propext, Classical.choice and Quot.sound,
and anyone can rerun the proofs from the public repository.

- Preprint (PDF, Zenodo): https://doi.org/[DOI]
- Lean proofs: https://github.com/FBS3R/FBS3R-Research-Archive (branch research/fbs3r-apex)
- arXiv endorsement code: [CODE]  (enter at https://arxiv.org/auth/endorse)

The paper states which ingredients are classical, which results are new as far as our search
found, and which statements are physical interpretation. An AI assistant helped with the
proofs and the drafting, and the Acknowledgments say so.

Thank you for your time. We understand if you cannot help.

Kind regards,
Andrei Preece and Boris Batenin
Independent Researchers, Berlin
ORCID 0009-0004-5978-795X, 0009-0000-7027-8583
