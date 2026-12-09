# Lean proof evidence for APEX manuscripts — 2026-12-08

The working manuscripts have partial formal coverage. Do not interpret a successful Lean lemma or a rational certificate as verification of every theorem in the manuscript. This index identifies archived evidence and exact outstanding obligations. No new Lean execution is claimed by this metadata revision.

## Claim-level evidence

| Manuscript | Proof record | Outstanding scope |
|---|---|---|
| APEX-2026-12-08-01 | [ExactEpochReconstruction](https://github.com/4vmp5pkwz4-pixel/Lean/tree/5a49b17c629a21f13101990970583c16611c0b47/APEX_DIRECTOR/Research/ExactEpochReconstruction) | Finite-family real projection, Helly/support theorem, uncertain-input sharpness and model bridge remain to be fully formalized. See P01-01–06. |
| APEX-2026-12-08-02 | [EpochOptimalDesign](https://github.com/4vmp5pkwz4-pixel/Lean/tree/07316b05101b8e78902d702635a62fad60ab07f0/APEX_DIRECTOR/Research/EpochOptimalDesign) | Real minimax distance, existence/uniqueness and general crossover remain to be fully formalized. See P02-01–05. |
| APEX-2026-12-08-03 | [FLRWJointIntervalLadderVerified](https://github.com/4vmp5pkwz4-pixel/Lean/tree/e258fe002ee5a17754bf3cada0e873fbcd68adfc/APEX_DIRECTOR/Research/FLRWJointIntervalLadderVerified) | Four additional rational Lean claims (scaled floor and equality, box attainability, quantitative gap, sharp below-line minimum) are verified; full real clipped-box range remains incomplete. See P03-01–05. |

### Other existing proof families

- [Independent-ratio cancellation](https://github.com/4vmp5pkwz4-pixel/Lean/tree/4c7f178b9465e41df61114bb01af1818750dfa91/APEX_DIRECTOR/Research/IndependentRatioLinearEpoch)
- [Six-observation exact certificates](https://github.com/4vmp5pkwz4-pixel/Lean/tree/88ca5c889381ac582fce50115e275381f34ef87a/APEX_DIRECTOR/Research/EpochSixLean)
- [R30 minimax evidence](https://github.com/4vmp5pkwz4-pixel/Lean/tree/08b409f58a30e199ed8c89c1ed26f33085f6e925/APEX_DIRECTOR/Research/ContinuousAdmissionR30)
- [R32 weighted branch and generated proof evidence](https://github.com/4vmp5pkwz4-pixel/Lean/tree/a19f5f74fe5a4b95e897662420ba951f03bff91d/APEX_DIRECTOR/Research/GenerativeScienceR32)
- [R31 principal FLRW branch](https://github.com/4vmp5pkwz4-pixel/Lean/tree/945602ada8f23f335e248fda2e3399092b2c9335/APEX_DIRECTOR/Research/FLRWBranchR31)

[Complete file-by-file proof index](https://github.com/4vmp5pkwz4-pixel/Lean/blob/d685bd2fa9e7592be468eb289174d38e3813c8a0/APEX_DIRECTOR/Research/PublicationProofCoverage20261208/PROOF_INDEX.md) · [Machine-readable proof coverage](https://github.com/4vmp5pkwz4-pixel/Lean/blob/d685bd2fa9e7592be468eb289174d38e3813c8a0/APEX_DIRECTOR/Research/PublicationProofCoverage20261208/PROOF_COVERAGE.json).

**Access limitation:** these eight proof families and the complete proof map are currently in an access-controlled research repository. The public archive has references, not a publicly replayable supplement for these papers. No private source, receipt payload, credentials, or unpublished results have been copied to this public branch by this editorial revision. A source-only release with approved rights, complete build pins, named exact theorem statements, dependency audits, and a reproducible script is required before claiming public artifact availability. The existing public [OpenProblems package](../../../Lean/OpenProblems/) is a separate baseline, not proof of these three manuscripts.

Lean 4.36.0; Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Verification tiers, source hashes and rejected attempts are retained in the private record. The public author convention is Andrei Preece and Boris Batenin; AI-assisted working manuscripts, final contribution and author approval pending external submission. See [publication and attribution protocol](../../../APEX/PUBLICATION_PROTOCOL.md).

## Revision 3 crosswalk — 2026-12-09

- [APEX-2026-12-08-01 v3 source](../../../All%20Preprints/2026_12_08_Sharp_Six_Observation_Certificates_for_Bounded_Error_Inversion_of_a_Saturating_Response_with_Uncertain_Inputs/2026_12_08_Sharp_Six_Observation_Certificates_for_Bounded_Error_Inversion_of_a_Saturating_Response_with_Uncertain_Inputs_v3.tex): Exact uncertain-input projection endpoints at half-width 1/10000, indispensable six-label support, exact declaration crosswalk; the general real projection and Helly/support theorem are still analytical.
- [APEX-2026-12-08-02 v3 source](../../../All%20Preprints/2026_12_08_Exact_Minimax_Design_for_Three_Calibrated_Saturating_Response_Measurements_under_Bounded_Heteroscedastic_Errors/2026_12_08_Exact_Minimax_Design_for_Three_Calibrated_Saturating_Response_Measurements_under_Bounded_Heteroscedastic_Errors_v3.tex): Both weighted odds-peak brackets, actual dependent R32 lower-envelope certificate and exact rational improvements over both alternative designs; general real minimax theorem remains analytical.
- [APEX-2026-12-08-03 v3 source](../../../All%20Preprints/2026_12_08_Sharp_Curvature_Intervals_for_the_Principal_Branch_FLRW_Distance_Sum_Rule_with_Uncertain_Leg_Distances/2026_12_08_Sharp_Curvature_Intervals_for_the_Principal_Branch_FLRW_Distance_Sum_Rule_with_Uncertain_Leg_Distances_v3.tex): Four verified rational joint-box results, quantitative gap theorem, sharp below-line minimum and derivative-free ordered-path proof; full real clipped-box range remains analytically proved, not fully Lean-formalized.

The added arithmetic is checked by [verify_revision3.py](verify_revision3.py), with [recorded output](verification_v3.log). Archived Lean acceptance and prior preliminary passes retain their original scope. No new Lean replay, change of signed production authority, or proof of the remaining full real statements is asserted.
