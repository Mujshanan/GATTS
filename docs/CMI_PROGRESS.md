# GATTS–CMI execution dashboard

Snapshot: 2026-12-19  
Repository: [Mujshanan/GATTS](https://github.com/Mujshanan/GATTS)  
Work branch: `cmi/migrate-source-trace-and-progress`  
Base: `main` at `65bf97d29dd2e6f4c035de26a23f1cac8b96e878`

> Percentages below are planning estimates for visible work tracking, not probabilities, proof-strength scores, or claims about the truth of the Navier–Stokes result. Each percentage is tied to the listed milestone scope.

## At-a-glance

| Workstream | Progress | Meaning |
|---|---:|---|
| Migrated GATTS proof kernel | 90% | Core modules and the finite CMI source ledger are present; branch CI still pending |
| CBC cross-runtime semantics | 100% | Nine shared decision vectors and the Lean/Python conformance route are recorded |
| Local proof-carrying soundness | 100% | Conditional theorem formalized |
| Global well-founded recovery | 100% | Conditional soundness theorem formalized |
| Finite rank producer/checker | 100% | Finite supplied-graph ranking and cycle regression formalized |
| CMI source-observed T2 trace | 70% | Principal C path and multi-level analytic-step branches traced; transitive closure incomplete |
| T2 elaborated dependency completeness | 20% | Manual source ledger exists; independent extraction/completeness proof absent |
| Inverse estimate correspondence | 25% | (m+4/m+5) mismatch reproduced; endpoint path attribution unresolved |
| Pressure-flux audit | 75% | Actual C consumer and closure traced; independent derivation assumptions still need review |
| C/D formal-to-target correspondence | 0% | Exact endpoint certificates not instantiated |
| CMI endpoint certification | 0% | Correct current verdict is ABSTAIN |

## Visual progress

- <badge color="success">100%</badge> **CBC vectors:** shared nine-case fixture and cross-runtime generation path.
- <badge color="success">100%</badge> **Well-founded theorem:** global soundness conditional on rank, dependency closure, and proof-carrying witnesses.
- <badge color="success">100%</badge> **Finite rank checking:** Kahn-style producer plus kernel-checked acceptance for the declared graph.
- <badge color="info">90%</badge> **Migration:** missing `CMICSourceTrace.lean` has been copied into this branch and imported by `Main.lean`; CI is the remaining verification gate.
- <badge color="info">70%</badge> **CMI T2 source trace:** the selected-candidate spine, pressure comparison, and multiple levels of `CorrectionAnalyticStep.step` have source-observed traces.
- <badge color="warning">20%</badge> **T2 completeness:** source locators are still strings; the actual compiled dependency closure is not yet proven complete.
- <badge color="warning">75%</badge> **Pressure flux:** formal C closure consumes the Lean envelope; paper-to-code correspondence and premise audit remain.
- <badge color="danger">0%</badge> **Endpoint certificates:** neither whole-space C nor periodic D is independently certified by GATTS–CMI.

## Current implementation change

The original `NS-3D-Research/gatts-cmi-foundation` source branch contains `formalization/GATTS-CMI/GATTS/CMICSourceTrace.lean`. The migrated `GATTS/main` branch had the core modules but omitted this file and did not import it.

This branch now:
1. Adds `GATTS/CMICSourceTrace.lean` unchanged from the source branch.
2. Adds `import GATTS.CMICSourceTrace` to `Main.lean`.
3. Updates `docs/CMI_SOURCE_AUDIT.md` with the refined pressure-flux consumer finding, inverse-estimate boundary, analytic-step trace, and migration gap.

**Verification state:** changes committed to this branch; no CI result for this branch is claimed yet. The next gate is the pinned Lean 4.19.0 build and executable test. The independent Lean 4.35.0 paranoid lane should also pass before the migration is marked verified.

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
| Covariance assembly and harmonic covariance sub-lemmas | Partially expanded |
| Signed covariance increment/remainder | Partially expanded |
| Wave-stage and debt reconstruction | Partially expanded |
| Temporal/rank and alias regularity | Partially expanded |
| All helper premises and implicit/generated dependencies | Open |
| Compare against elaborated upstream dependency graph | Open |
| Exact C/D proposition correspondence | Open |
| Endpoint certificates | Not instantiated |

## Next gates

1. **Build gate:** run `lake build` and `lake exe gatts` on this branch; repair only compiler/test failures.
2. **T2 gate:** continue below the current analytic-step frontier: harmonic covariance support lemmas, signed-family remainder, gauge debt reconstruction, temporal/rank debt estimates, and alias estimates.
3. **Completeness gate:** extract dependencies from the pinned upstream Lean build and compare them with the manually recorded graph; imports alone are not edges.
4. **T4 gate:** instantiate exact C and D propositions from pinned upstream declarations and prove formal-to-target correspondence.
5. **Endpoint gate:** issue a certificate only after proof, source, dependency, and correspondence obligations all close.

## Non-negotiable reporting rule

Do not convert source-observed edges, source strings, field enumerations, successful finite-graph checks, or repository CI into a CMI endpoint proof. Keep the endpoint at **ABSTAIN** until the exact endpoint certificate exists.
