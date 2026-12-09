# APEX review (REVTeX 4.2, PRD/PRA style)

- [Revision 2, 9 December 2026](apex_review_v2.tex): archive-standard authors, independently replayed Genesis contracts, links to companion manuscripts, explicit scope. Final author contributions and affiliation/correspondence confirmation required before external submission.
- [Original review](apex_review.tex) and [bibliography](apex_review.bib) retained unchanged.
- [Genesis replay provenance](../../Genesis/PROVENANCE.json), [unified catalog](../../../MANUSCRIPT_CATALOG.md).

Build revision 2 with `pdflatex -no-shell-escape apex_review_v2 && bibtex apex_review_v2 && pdflatex -no-shell-escape apex_review_v2 && pdflatex -no-shell-escape apex_review_v2`. Use the existing free pinned TeX environment. The [matching revision 2 PDF](apex_review_v2.pdf) has 9 pages. Authors, layout, bibliography and companion references were checked. See [SHA-256](PDF_SHA256SUMS_V2.txt). The source contains layout-only fixes to two wide tables and headings, and explicit PDF author metadata; scientific statements and evidence are unchanged. Historical registry counts are not incremented by the ten-contract integration.
