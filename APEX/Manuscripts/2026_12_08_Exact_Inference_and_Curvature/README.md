# APEX: exact inverse inference, minimax design and curvature

Three scientific revisions, 9 December 2026. Original dates and manuscript IDs retained; v1/v2 sources and PDFs remain intact. Human author convention: Andrei Preece and Boris Batenin; AI assistance disclosed; final approval before external submission remains required.

## APEX-2026-12-08-01

[Sharp six-observation certificates for bounded-error inversion of a saturating response with uncertain inputs](../../../All%20Preprints/2026_12_08_Sharp_Six_Observation_Certificates_for_Bounded_Error_Inversion_of_a_Saturating_Response_with_Uncertain_Inputs/) · [v3 source](2026_12_08_Sharp_Six_Observation_Certificates_for_Bounded_Error_Inversion_of_a_Saturating_Response_with_Uncertain_Inputs_v3.tex) · [v3 PDF](2026_12_08_Sharp_Six_Observation_Certificates_for_Bounded_Error_Inversion_of_a_Saturating_Response_with_Uncertain_Inputs_v3.pdf) · [v2 PDF](2026_12_08_Sharp_Six_Observation_Certificates_for_Bounded_Error_Inversion_of_a_Saturating_Response_with_Uncertain_Inputs.pdf)

Exact uncertain-input projection endpoints at half-width 1/10000, indispensable six-label support, exact declaration crosswalk; the general real projection and Helly/support theorem are still analytical.

## APEX-2026-12-08-02

[Exact minimax design for three calibrated saturating-response measurements under bounded heteroscedastic errors](../../../All%20Preprints/2026_12_08_Exact_Minimax_Design_for_Three_Calibrated_Saturating_Response_Measurements_under_Bounded_Heteroscedastic_Errors/) · [v3 source](2026_12_08_Exact_Minimax_Design_for_Three_Calibrated_Saturating_Response_Measurements_under_Bounded_Heteroscedastic_Errors_v3.tex) · [v3 PDF](2026_12_08_Exact_Minimax_Design_for_Three_Calibrated_Saturating_Response_Measurements_under_Bounded_Heteroscedastic_Errors_v3.pdf) · [v2 PDF](2026_12_08_Exact_Minimax_Design_for_Three_Calibrated_Saturating_Response_Measurements_under_Bounded_Heteroscedastic_Errors.pdf)

Both weighted odds-peak brackets, actual dependent R32 lower-envelope certificate and exact rational improvements over both alternative designs; general real minimax theorem remains analytical.

## APEX-2026-12-08-03

[Sharp curvature intervals for the principal-branch FLRW distance-sum rule with uncertain leg distances](../../../All%20Preprints/2026_12_08_Sharp_Curvature_Intervals_for_the_Principal_Branch_FLRW_Distance_Sum_Rule_with_Uncertain_Leg_Distances/) · [v3 source](2026_12_08_Sharp_Curvature_Intervals_for_the_Principal_Branch_FLRW_Distance_Sum_Rule_with_Uncertain_Leg_Distances_v3.tex) · [v3 PDF](2026_12_08_Sharp_Curvature_Intervals_for_the_Principal_Branch_FLRW_Distance_Sum_Rule_with_Uncertain_Leg_Distances_v3.pdf) · [v2 PDF](2026_12_08_Sharp_Curvature_Intervals_for_the_Principal_Branch_FLRW_Distance_Sum_Rule_with_Uncertain_Leg_Distances.pdf)

Four verified rational joint-box results, quantitative gap theorem, sharp below-line minimum and derivative-free ordered-path proof; full real clipped-box range remains analytically proved, not fully Lean-formalized.

## Reproduce

Run `python3 verify_exact.py && python3 verify_revision3.py` in this directory. Check `sha256sum -c SHA256SUMS_V3.txt`. Prior source and PDF manifests remain unchanged. See [PDF_BUILD.md](PDF_BUILD.md), [proof index](PROOF_INDEX.md) and [unified catalog](../../../MANUSCRIPT_CATALOG.md).

Revision 3 PDFs match the exact sources. See the [binary checksums](PDF_SHA256SUMS_V3.txt). No new Lean runs or simulations are claimed.
