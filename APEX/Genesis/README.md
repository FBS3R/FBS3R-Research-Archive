# APEX Genesis — Observable Reality integration

This is a candidate integration of the ten previously certified Observable Reality contracts, not a new scientific discovery or a claim that the combined module has already replayed in CI.

## Provenance and gate

- Baseline APEX source: commit `3f049b00fa3222e8cc911fc93974ec6795f3e76f`. The `APEX/Lean` tree at integration parent `a6b2a8f` is identical.
- The archived final local Lean replay reports 10/10; the archive's 1749 SHA-256 entries were verified. See `PROVENANCE.json` for hashes and the distinction between archived individual replays and this new combined source.
- `APEX/Lean/APEX/Observability/GenesisBase.lean` is the exact assembled source, with ten frozen contract checks and axiom reports. No changes were made to the old APEX Lean files, old registry, or manuscripts.
- Run `bash APEX/Genesis/ci_check.sh` after building APEX in the pinned Lean environment (Linux; GNU sha256sum). It verifies the exact source digest, Lean exit status with warnings as errors, and uses the existing APEX certification gate to require precisely ten axiom verdicts with only the allowed standard axioms.
- The separate GitHub Actions job performs this replay. Merge only after the combined replay and existing APEX CI are successful. Until then the combined source is REPLAY_REQUIRED, regardless of earlier individual results.

The original 1198-declaration registry is retained unchanged. These ten targets have a separate registry so no existing claim is silently reclassified. The new module can subsequently be imported by Lean research modules as `APEX.Observability.GenesisBase` once built.

## Scientific scope

The results concern stated normed-space, formal-series, heat-trace and lens-space multiplicity contracts. Geometric/physical interpretation and world priority require separate review. Open conjectures, agent scratch files, local paths, private research notes, logs and credentials are deliberately excluded from this public candidate. New mathematical results should be developed and checked separately, with explicit provenance and an independent novelty assessment before publication.
