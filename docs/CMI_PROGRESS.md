# GATTS–CMI execution dashboard

Snapshot: 2026-12-19  
Repository: [Mujshanan/GATTS](https://github.com/Mujshanan/GATTS)  
Work branch: `cmi/migrate-source-trace-and-progress`  
PR: [#5](https://github.com/Mujshanan/GATTS/pull/5)  
Base: `main` at `65bf97d29dd2e6f4c035de26a23f1cac8b96e878`

> Percentages are planning estimates for visible work tracking, not probabilities, proof-strength scores, or claims about the truth of the Navier–Stokes result. Each percentage is tied to the listed milestone scope.

## At-a-glance

| Workstream | Progress | Meaning |
|---|---:|---|
| Migrated GATTS proof kernel | 100% | Migration compiles; pinned Lean 4.19 CI, executable test, and independent Lean 4.35 paranoid lane pass |
| CBC cross-runtime semantics | 100% | Nine shared decision vectors and the Lean/Python conformance route are recorded |
| Local proof-carrying soundness | 100% | Conditional theorem formalized |
| Global well-founded recovery | 100% | Conditional soundness theorem formalized |
| Finite rank producer/checker | 100% | Finite supplied-graph ranking and cycle regression formalized |
| CMI source-observed T2 trace | 78% | Covariance diagonalization, fixed overlap bound, and multiple second-level dependency contracts reproduced; full closure incomplete |
| T2 elaborated dependency completeness | 20% | Manual source ledger exists; independent extraction/completeness proof absent |
| Inverse estimate correspondence | 25% | (m+4/m+5) mismatch reproduced; endpoint path attribution unresolved |
| Pressure-flux audit | 75% | Actual C consumer and closure traced; independent derivation assumptions still need review |
| C/D formal-to-target correspondence | 0% | Exact endpoint certificates not instantiated |
| CMI endpoint certification | 0% | Correct current verdict is ABSTAIN |

## Visual progress

- <badge color="success">100%</badge> **Migration and CI:** Lean 4.19 build plus `lake exe gatts` passed; independent Lean 4.35 build plus `lake check --paranoid` passed.
- <badge color="success">100%</badge> **CBC vectors:** shared nine-case fixture and cross-runtime generation path.
- <badge color="success">100%</badge> **Well-founded theorem:** global soundness conditional on rank, dependency closure, and proof-carrying witnesses.
- <badge color="success">100%</badge> **Finite rank checking:** Kahn-style producer plus kernel-checked acceptance for the declared graph.
- <badge color="info">78%</badge> **CMI T2 source trace:** covariance support-induced diagonalization and fixed overlap control (factor 2,250), signed covariance split, wave-stage premise contract, temporal/rank reconstruction, and alias-refresh consumers have been reproduced from pinned source.
- <badge color="warning">20%</badge> **T2 completeness:** source locators are still strings; the actual compiled dependency closure is not yet proven complete.
- <badge color="warning">75%</badge> **Pressure flux:** formal C closure consumes the Lean envelope; paper-to-code correspondence and premise audit remain.
- <badge color="danger">0%</badge> **Endpoint certificates:** neither whole-space C nor periodic D is independently certified by GATTS–CMI.

## Verification evidence

Both required GitHub Actions runs completed successfully for head commit `44cceac9272fdc799d039818cac4079154125a68`:

| Lane | Run | Result |
|---|---:|---|
| Lean CI | [#78](https://github.com/Mujshanan/GATTS/actions/runs/50440611821) | <badge color="success">PASS</badge> |
| Lean independent audit | [#57](https://github.com/Mujshanan/GATTS/actions/runs/50440611777) | <badge color="success">PASS</badge> |

The Lean CI workflow runs the Lean build and `lake exe gatts`. The independent lane selects Lean 4.35.0, builds, and runs `lake check --paranoid`. This verifies the migrated repository state under those workflows; it does not establish source-graph completeness or an endpoint theorem. The new T2 expansion document will receive its own PR checks.

## Current implementation change

This branch:
1. Adds `GATTS/CMICSourceTrace.lean` unchanged from the retained source branch.
2. Adds `import GATTS.CMICSourceTrace` to `Main.lean`.
3. Updates `docs/CMI_SOURCE_AUDIT.md` with the refined pressure-flux consumer finding, inverse-estimate boundary, analytic-step trace, and migration gap.
4. Adds [`docs/CMI_T2_EXPANSION.md`](CMI_T2_EXPANSION.md), recording pinned source blob IDs, exact theorem premises, the second-level dependency frontier, and the third-level covariance support/overlap route.

The original `NS-3D-Research` source branch was not modified by this migration.

## CMI T2 work breakdown

| Subtask | Status |
|---|---|
| Endpoint adapter and C theorem bridge | Source-observed |
| Selected candidate construction spine | Source-observed |
| Whole-space uniqueness and pressure-flux consumer | Source-observed |
| Initial invariant 36-field inventory | Lean bookkeeping checked |
| Particular-cycle 12-field inventory | Lean bookkeeping checked |
| Correction StepData 20-field inventory | Lean bookkeeping checked |
| Correction StepResult 8-field inventory | Lean bookkeeping checked |
| Main analytic-step operations | Source-observed |
| Particular covariance: support diagonalization and fixed-overlap summation | Third-level source-observed |
| Signed covariance increment/remainder split | Second-level source-observed |
| First wave-stage premise contract | Second-level source-observed |
| Temporal/rank primitive reconstruction | Second-level source-observed |
| Alias refresh and gauge-estimate consumers | Second-level source-observed |
| Uniform Fourier coefficient and native support witness constructors | Open
| Signed remainder sum and lower support/bound chain | Open |
| Gauge debt, temporal/rank increment, and alias-decay internals | Open |
| All helper premises and implicit/generated dependencies | Open |
| Compare against elaborated upstream dependency graph | Open |
| Exact C/D proposition correspondence | Open |
| Endpoint certificates | Not instantiated |

## Next gates

1. **Lower-level T2:** expand the uniform Fourier coefficient and native support witnesses, `remainder_sum_mem`, `gaugeWaveStage_mean_from_covariance`, `temporalIncrement_moving`, `rankIncrement_moving`, and `GaugeAliasDecay` estimates.
2. **Completeness:** extract dependencies from the pinned upstream Lean build and compare them with the manually recorded graph; imports alone are not edges.
3. **T4 correspondence:** instantiate exact C and D propositions from pinned upstream declarations and prove formal-to-target correspondence.
4. **Endpoint:** issue a certificate only after proof, source, dependency, and correspondence obligations all close.

## Non-negotiable reporting rule

Do not convert source-observed edges, source strings, field enumerations, successful finite-graph checks, or repository CI into a CMI endpoint proof. Keep the endpoint at **ABSTAIN** until the exact endpoint certificate exists.
