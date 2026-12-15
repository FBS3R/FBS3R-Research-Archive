# Peer-review candidate — S3 capacity / sharp Bekenstein-type constant

**Status: REVIEW CANDIDATE, NOT YET SUBMISSION-CLEARED.** Source snapshot: e4b403675f614c27584618a56acc6913efb856d7. Original proofs are copied byte-for-byte, not rewritten. Source archive reported successful Lean checks; this preparation has independently run the exact arithmetic script (PASS; see ARITHMETIC_CHECK_LOG.txt), but has not run Lean or compiled PDFs. Author names, affiliations and declarations must be approved by humans.

## Contents
- manuscript.tex: corrected REVTeX 4.2 PRD candidate (original manuscript remains untouched).
- supplement.tex: self-contained formalization supplement; build both PDFs using bash build.sh.
- proofs/: unchanged Lean files, original source README and original replay script.
- lean-toolchain and verify.sh: pinned replay and 13 theorem axiom checks.
- independent_check.py and ARITHMETIC_CHECK_LOG.txt: exact integer/rational checks independent of Lean and the actual transcript.
- COVER_LETTER.md, SUBMISSION_METADATA.md, AUDIT.md, README.TXT, PROVENANCE.md.

## Reviewer quick start
1. Install Python 3 and Lean via elan: elan toolchain install leanprover/lean4:v4.36.0
2. From this directory: bash verify.sh
3. Install TeX Live with REVTeX 4.2 and latexmk; run bash build.sh.
4. Save lean-kernel.log and lean-version.txt with actual run status. Inspect both PDFs.
5. Read AUDIT.md and complete SUBMISSION_METADATA.md before sending.

Journal target is provisionally Physical Review D, not a confirmed choice. APS instructions: https://journals.aps.org/prd/authors ; https://journals.aps.org/authors/appropriate-use-ai-tools ; https://journals.aps.org/authors/supplemental-material-instructions .

Do not claim independent peer review, a fresh kernel run, a DOI for this new work, or an experimental or general gravitational entropy bound.
