# Migration provenance

- Destination: [Mujshanan/GATTS](https://github.com/Mujshanan/GATTS), branch `main`.
- Source: [Mujshanan/NS-3D-Research](https://github.com/Mujshanan/NS-3D-Research).
- Source branch: `gatts-cmi-foundation`.
- Source branch HEAD at migration: `8ade57203d84f0df786c7a7738aae4e2101a7d43`.
- Source branch commit: https://github.com/Mujshanan/NS-3D-Research/commit/8ade57203d84f0df786c7a7738aae4e2101a7d43
- Original project path: `formalization/GATTS-CMI/`.
- Lean toolchain: Lean 4.19.0.
- Migration policy: copy original Lean source and benchmark artifacts without changing theorem statements; retain NS-3D-Research as the original research record.

## Migrated files

- `GATTS/ClaimSemantics.lean`
- `GATTS/Obligations.lean`
- `GATTS/Benchmark.lean`
- `GATTS/ProofCarrying.lean`
- `GATTS/Recovery.lean`
- `GATTS/WellFoundedRecovery.lean`
- `GATTS/RankCertificate.lean`
- `GATTS/RankChecker.lean`
- `GATTS/TopologicalProducer.lean`
- `GATTS/CMIApplication.lean`
- `Main.lean`
- `scripts/generate_cbc_lean_vectors.py`
- `conformance/cbc_decisions.json`
- `docs/CMI_SOURCE_AUDIT.md`
- `docs/MIGRATED_GATTS_CMI_README.md`

The source README distinguishes an earlier successful CI run for the pre-rank-certificate core from later rank-checker and topological-producer additions that had not yet been verified on the source branch. The destination build must therefore be treated as a fresh verification, not inherited certification.

## Integrity boundary

The source branch SHA above identifies the migration point. The per-file blob SHAs are available in the Git history of the destination and source repositories. The Lean `SourceBinding` fields remain identifiers; their presence does not authenticate source bytes or prove source-to-claim correspondence.
