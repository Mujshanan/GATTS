# GATTS — Generalized Adaptive Test-Time Scaling

GATTS is a research framework for adaptive, evidence-driven allocation of computational effort across heterogeneous methods: analytical reasoning, numerical solvers, symbolic computation, machine learning, proof assistants, and external tools.

Its central question is: given a claim, current evidence, available methods, and a finite resource budget, which computational action should be taken next, and when is the evidence sufficient to continue, stop, accept, reject, or abstain?

## Responsibilities
- Adaptive orchestration and computational action selection.
- Resource allocation across time, memory, and compute budgets.
- Evidence/state management, typed obligations, and invalidation.
- Dependency-aware selective certificate recovery.
- Proof-carrying composition under justified well-founded dependency orders.
- Application benchmarks in Navier–Stokes/CMI, AG-FEM, and structural engineering.

GATTS does not turn numerical convergence, model confidence, or an external tool response into a mathematical proof. Proof validity and correspondence to the intended claim require an appropriate checker or proof system.

## Migrated foundation

The initial Lean project is copied from [NS-3D-Research](https://github.com/Mujshanan/NS-3D-Research), branch [gatts-cmi-foundation](https://github.com/Mujshanan/NS-3D-Research/tree/gatts-cmi-foundation), originally under `formalization/GATTS-CMI`.

The migration preserves CBC claim semantics, typed obligations, proof-carrying dependencies, selective recovery, well-founded recovery, rank certificates, executable rank checking, topological rank production, CMI application definitions, the CMI benchmark, the source audit, and shared CBC conformance vectors. The original repository is retained unchanged.

Source files were copied without rewriting their theorem statements. The source README is preserved at `docs/MIGRATED_GATTS_CMI_README.md`; the source audit is at `docs/CMI_SOURCE_AUDIT.md`.

## Verification boundary

The source README reports an earlier CI pass for the pre-rank-certificate core, but explicitly says the latest rank-checker and topological-producer additions had not yet been confirmed by CI on their source commit. This migration is therefore **not yet verified on this repository** until its own build and executable checks pass.

The CMI dependency graph remains provisional. Source digests are identifiers until authenticated outside Lean. The project does not prove the disputed PDE estimates or claim a CMI resolution.

## Build

Requires Lean 4.19.0 and Lake:

```bash
lake build
lake exe gatts
```

## Related projects
- **CAP:** proof construction, proof-object verification, and trust accounting.
- **CAL:** evidence integrity, provenance validation, and claim-bounded decisions.
- **AG-FEM solver/application repositories:** domain solvers and numerical evidence.
- **NS-3D-Research:** original research and benchmark source, retained independently.

## Immediate milestones
1. Reproduce the migrated Lean build and executable checks.
2. Keep CI green on the current source state.
3. Generalize adaptive policy and resource-allocation interfaces without changing the migrated proof kernel.
4. Replace provisional dependencies with audited, source-derived witnesses.
5. Define a versioned certificate interface with CAP and CAL.
6. Add non-CMI benchmarks and fixed-budget comparisons.

## PRA-001 proof attestation

The first PRA-001 reference model is in [GATTS/Attestation.lean](GATTS/Attestation.lean), with typed positive, negative, bounded-domain, timeout, and contract-violation fixtures in [GATTS/AttestationFixtures.lean](GATTS/AttestationFixtures.lean). The normative protocol draft is [docs/PRA-001.md](docs/PRA-001.md). Proposers remain untrusted; final PROVED/REFUTED admission is conditional on the external audit predicate. This Lean model does not implement cryptographic envelope verification, axiom-closure scanning, or the production ledger.

## Lean tooling

See [Lean tooling and verification stack](docs/LEAN_TOOLING.md). The pinned Lean 4.19.0 build remains the compatibility baseline. A separate Lean 4.35.0 `lake check --paranoid` CI lane is enabled:

- [Independent audit workflow](https://github.com/Mujshanan/GATTS/actions/workflows/lean-independent-audit.yml)
