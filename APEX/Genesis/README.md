# APEX Genesis — Observable Reality integration

The ten Observable Reality contracts have been integrated after successful independent combined-source and existing APEX CI gates. This is a verified formal integration, not a new scientific discovery or a validation of physical interpretation.

## Provenance and gate

- Baseline APEX source: commit `3f049b00fa3222e8cc911fc93974ec6795f3e76f`. The `APEX/Lean` tree at integration parent `a6b2a8f` is identical.
- The archived final local Lean replay reports 10/10; the archive's 1749 SHA-256 entries were verified. See `PROVENANCE.json` for hashes and the distinction between archived individual replays and this new combined source.
- `APEX/Lean/APEX/Observability/GenesisBase.lean` is the exact assembled source, with ten frozen contract checks and axiom reports. No changes were made to the old APEX Lean files, old registry, or manuscripts.
- Run `bash APEX/Genesis/ci_check.sh` after building APEX in the pinned Lean environment (Linux; GNU sha256sum). It verifies the exact source digest, Lean exit status with warnings as errors, and uses the existing APEX certification gate to require precisely ten axiom verdicts with only the allowed standard axioms.
- The separate GitHub Actions job performs this replay. Both required gates passed: [combined replay](https://github.com/FBS3R/FBS3R-Research-Archive/actions/runs/47668360459) and [existing APEX CI](https://github.com/FBS3R/FBS3R-Research-Archive/actions/runs/47668360202). Integrated at commit `244f2db30657ee69a03ed90a2e1b00edd8447454`. The status is CI_PASS_10_OF_10.

The original 1198-declaration registry is retained unchanged. These ten targets have a separate registry so no existing claim is silently reclassified. The new module can subsequently be imported by Lean research modules as `APEX.Observability.GenesisBase` once built.

## Scientific scope

The results concern stated normed-space, formal-series, heat-trace and lens-space multiplicity contracts. Geometric/physical interpretation and world priority require separate review. Open conjectures, agent scratch files, local paths, private research notes, logs and credentials are deliberately excluded from this public candidate. New mathematical results should be developed and checked separately, with explicit provenance and an independent novelty assessment before publication.
