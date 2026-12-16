# Lean tooling stack for GATTS

This document records which Lean ecosystem tools belong in the GATTS workflow, what they are trusted to do, and what is not yet enabled. Tools are classified by role; installing a tool does not make its output a proof.

## 1. Pinned development baseline

Current project toolchain: Lean 4.19.0 (see `lean-toolchain`).

Required local commands:

```bash
lake build
lake exe gatts
```

Use elan to manage toolchains and the Lean 4 VS Code extension for interactive development. Do not silently change the pinned toolchain while migrating the existing GATTS-CMI proof source.

## 2. Kernel and independent proof checking

### Current baseline
- Lean's kernel checks elaborated proof terms during compilation.
- Record important theorem dependencies with `#print axioms theoremName` and inspect suspicious declarations and imported assumptions.
- Keep the successful Lean 4.19.0 build as the compatibility baseline.

### Newer independent-checking lane
Lean 4.35.0 introduced the integrated `lake check` / `lake comparator` workflow and bundles multiple checkers. The GATTS main toolchain remains 4.19.0 until compatibility is deliberately reviewed. A separate CI workflow tests the same source on Lean 4.35.0 and runs:

```bash
lake build
lake check --paranoid
```

The paranoid check invokes Lean's checker stack, including leanchecker-paranoid, lean4lean, nanoda, con-leche, and con-ron. It is an additional assurance lane, not a replacement for the pinned baseline. Check the workflow result before claiming that a given commit passed it.

Useful upstream references:
- Lean Lake documentation: https://lean-lang.org/doc/reference/latest/Build-Tools-and-Distribution/Lake/
- con-leche: https://github.com/leanprover/con-leche
- con-ron: https://github.com/leanprover/con-ron
- lean4lean: https://github.com/digama0/lean4lean
- nanoda: https://github.com/ammkrn/nanoda_lib

## 3. Exact claim / solution comparison

Use `lake comparator` when GATTS has a stable, independently reviewed challenge module containing the exact intended theorem statements.

The comparator should check:
- challenge and solution theorem statements match;
- permitted axioms are explicit;
- the solution proof is kernel-checked;
- paranoid mode accepts the proof with the configured independent checkers.

Do not create a comparator target by copying the solution theorem statement into both sides without independent review. The challenge is a specification boundary, not a duplicate generated from the implementation.

## 4. Dependency and trust-cone inspection

Candidate tools:
- lean4-dep-audit: trace a declaration's transitive dependencies to axioms, extern declarations, and native sources — https://github.com/levzlotnik/lean4-dep-audit
- import-graph: inspect package/module import structure — https://github.com/leanprover-community/import-graph
- Lean Atlas / Compass: visualize declaration dependencies and compute review cones — https://github.com/NyxFoundation/lean-atlas

Use these to identify dependencies and prioritize review. A dependency graph is not a proof of semantic correspondence or source completeness.

## 5. Formalization documentation

When GATTS has a stable mathematical blueprint, use:
- leanblueprint: https://github.com/PatrickMassot/leanblueprint
- checkdecls: validate that blueprint `\\lean{...}` references resolve to declarations in the compiled project.
- KnowTeX: optional dependency graph for source LaTeX/Markdown outside the Lean build — https://github.com/ElifUskuplu/KnowTex

Suggested future commands after a blueprint exists:

```bash
lake build
leanblueprint web
leanblueprint checkdecls
```

Do not claim that blueprint prose is kernel-verified; the Lean declaration is authoritative.

## 6. Search and proof-development assistance

- LeanExplore: search existing Lean/Mathlib declarations before formalizing a lemma — https://github.com/lean-explore/lean-explore
- ProofLoom: research workflow for proof-obligation-driven theory construction; use as an optional development methodology, not as a verifier — https://github.com/Trace231/ProofLoom
- ProofPatch: statement review/pinning is a relevant research direction. Evaluate the actual upstream implementation and its maintenance/security status before making it a required CI dependency.
- LeanTrail and paper-to-Lean alignment systems: use as review aids only; formal statement correctness and paper correspondence still require an independently reviewed challenge/specification.

AI-generated proofs and tool suggestions are untrusted until compiled and checked. GATTS may schedule these tools; it must not promote their confidence scores into proof evidence.

## 7. GATTS-specific use

Apply the stack to:
1. audit the migrated CBC, obligations, recovery, ranking, and CMI declarations;
2. record theorem axiom/dependency reports;
3. create reviewed challenge statements for selected recovery and soundness theorems;
4. use independent checking on the newer toolchain lane;
5. publish a LeanBlueprint only after the theorem statements and dependency graph stabilize.

## 8. Not enabled yet

The following are not yet mandatory dependencies:
- comparator challenge files (no reviewed challenge suite has been committed);
- LeanBlueprint / checkdecls (no blueprint has been authored);
- Lean Atlas, KnowTeX, LeanExplore, ProofLoom, and ProofPatch automation;
- any tool whose exact upstream project, release, or reproducible installation cannot be verified.

The `ACE/SemantEq` labels from earlier brainstorming are not added as dependencies: no sufficiently unambiguous maintained upstream project was established for those names.

## Trust rule

GATTS is the adaptive orchestrator. A tool can propose a lemma, inspect dependencies, export declarations, or check proof terms. Only the declared proof checker establishes acceptance of the formal proposition; CAL separately validates evidence integrity and provenance; manuscript-to-formal correspondence remains a distinct obligation.


## 9. Active comparator and trust-audit workflow

The `tools/lean-verification-stack-v1` branch adds:
- `GATTSChallenge.lean`: a challenge-side copy of the exact proposition for `well_founded_selective_recovery_sound`, with the proof intentionally left as a challenge hole.
- `comparator.json`: fixes the challenge module, solution module, theorem name and permitted standard axioms.
- `GATTS/TrustAudit.lean`: prints axiom dependencies for the principal proof-carrying, recovery, ranking and finite-producer theorems.
- `.github/workflows/lean-comparator.yml`: runs `lake comparator --paranoid --json` on Lean 4.35.0 in a clean, sandbox-capable Linux job, and separately prints the theorem trust-cone report.

The comparator job registers the challenge library only in its isolated CI checkout. The challenge contains `sorry` by design and is not included in the normal library's default paranoid-check target. The challenge statement is not third-party-authored: it is a separate copy of the solution target. A human reviewer must validate its correspondence to the intended mathematical claim before relying on it as an independent specification.

The Lean 4.19.0 pinned build and the existing Lean 4.35.0 `lake check --paranoid` lane remain separate.


## 10. Additional active analysis tools and build-integrity correction

- **lean4-dep-audit** is run in a separate Lean 4.29.0 job, pinned to upstream commit `5289de326e9b5a60e805f0a3f0b51cc2b73b57a3`. It audits the transitive dependency cone for the finite well-founded recovery theorem and emits a JSON artifact. The current successful run reported 14 visited declarations and no non-standard findings under the standard filter. This is supplementary static trust analysis, not a proof checker.
- **LeanExplore** is used in a non-gating discovery workflow to search existing Lean declarations for well-founded induction and list/Boolean lemmas. Results are suggestions only and must be compiled and checked before reuse.
- The project now has an explicit `GATTS.lean` library root and Lake default targets for both the library and executable. This corrects an earlier CI weakness: before the default-target annotations, bare `lake build` printed “Nothing to build,” so historical green build runs did not verify the Lean source. Treat those earlier green runs as non-evidence. The current branch's new builds compile the library and executable.

## 11. Tools deliberately deferred

- **importGraph / Lean Atlas:** dependency visualization and semantic review-cone tools. Defer adding these Lake dependencies until the base proof/checker lanes are stable; they change the dependency graph and require separate compatibility review.
- **LeanBlueprint / checkdecls:** activate when the source-paper theorem inventory and stable declaration-to-paper mapping exist. No blueprint is claimed yet.
- **KnowTeX:** useful once the manuscript's LaTeX/Markdown theorem structure is available; its inferred edges are documentation aids, not proof evidence.
- **ProofLoom:** a specialized proof-obligation-driven research workflow for stochastic optimization, not a general GATTS runtime dependency.
- **ProofPatch and LeanTrail:** statement review and paper-to-Lean alignment research tools. Keep them as human-review aids until a pinned, reproducible integration and evaluation protocol is selected.
