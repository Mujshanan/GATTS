# GATTS-CMI

A standalone Lean 4 project for dependency-aware certification of mathematical proofs, initially benchmarked against proof-correspondence issues in the three-dimensional incompressible Navier--Stokes forced blow-up literature.

## Scope

This project formalizes a small, general proof-obligation and certificate-transfer kernel. It does **not** formalize the Navier--Stokes equations, prove either disputed PDE estimate, or claim a resolution of a Clay Millennium problem.

The first benchmark records two distinct correspondence cases:

1. The manuscript's Lemma 8.6 inverse estimate is stated with an `m+4`-derivative input, while the cited upstream Lean estimate is reported with an `m+5`-derivative input. The latter may be useful for a downstream smoothness argument, but it is not definitionally the same proposition.
2. The manuscript's pressure-flux estimate and the upstream Lean route have different forms. A separate companion Lean proof is reported to target the velocity-only manuscript estimate. Its exact hypotheses, source revision, and independent replay must be audited before marking it fully certified.

These are benchmark metadata and audit targets, not assertions that the overall mathematical construction is false.

The pinned source comparison, exact declaration names, equation locators, scope limits, and required follow-up checks are recorded in [SOURCE_AUDIT.md](SOURCE_AUDIT.md).

## Shared certification semantics: CBC

**Claim-Bounded Certification (CBC)** is the authoritative decision semantics shared by GATTS and CAL. It is not a parallel module with its own competing PASS/FAIL/ABSTAIN rules.

- **CBC** defines claims, evidence-compatible states, envelopes, decision strength, statistical-versus-deterministic evidence, and invalidation contracts.
- **GATTS** acquires evidence, allocates computation, and manages selective certificate recovery under CBC.
- **ASTT** tracks admissible state transitions and evidence invalidation.
- **GHRS–SCALE** allocates resources and routes unresolved cases to inspection or abstention.
- **CAL** enforces CBC decisions, validates evidence provenance, and records the certification result.
- **CAP/Lean** checks formal proof objects and proposition correspondence.
- **AG Solver** supplies numerical candidates, residuals, and bounds; it does not decide certification independently.

### Decision semantics

For a state claim (P) and evidence-compatible set (A(E)):

- PASS: every compatible state satisfies (P).
- FAIL (state-claim mode): every compatible state refutes (P).
- ABSTAIN: compatible states exist on both sides of (P).

For a universal guarantee over a declared envelope \\(\\Omega\\):

- PASS: every state in \\(\\Omega\\) satisfies the guarantee.
- FAIL: a verified counterexample exists inside \\(\\Omega\\).
- ABSTAIN: neither a proof nor a valid in-envelope counterexample is available.
- OUT_OF_ENVELOPE: the input is outside the declared domain; no prediction is issued.

These are two distinct claim modes. This avoids conflating uncertainty about one actual state with refutation of a universal guarantee over an envelope. Statistical calibration remains statistical evidence and cannot be silently promoted to a deterministic proof.

The formal starting point is `GATTS/ClaimSemantics.lean`. It is a specification draft pending compiler validation and review.

## Formal core

`GATTS/Obligations.lean` contains:

- shared CBC claim and envelope semantics in `GATTS/ClaimSemantics.lean`;
- typed obligation identifiers;
- dependency edges oriented `(dependent, prerequisite)`;
- inductive downstream invalidation closure;
- conservative dispositions (`inherited`, `recertified`, `withdrawn`, `abstain`);
- certificates that separate a formal theorem from its semantic correspondence;
- accepted-graph soundness and dependency-closure predicates;
- selective recovery: unaffected obligations retain old certificates, while invalidated obligations require replacement certificates;
- soundness of the recovered certificate graph, conditional on sound old and replacement proof sources;
- invalidation propagation and benchmark regression examples.

The soundness theorem is conditional: it requires a certificate for each accepted obligation. It does not manufacture proofs or establish correspondence automatically.

## Proof-carrying dependency witnesses

`GATTS/ProofCarrying.lean` adds an explicit witness layer:

- `SourceBinding` records source ID, revision, content digest, and locator. These are provenance identifiers; Lean does not authenticate the digest.
- `CorrespondenceWitness` carries a formal proof and an explicit equivalence to the intended target claim.
- `ProofCarryingObligation` lists the exact prerequisites for one obligation, proves that the list and graph neighborhood coincide, derives a formal statement from prerequisite targets, and carries an explicit equivalence from that formal statement to the intended target.
- `CorrespondenceWitness` is also available as a standalone proof-to-claim link.

The local soundness theorem composes the prerequisite derivation with the formal-to-target equivalence and is conditional on proofs of every declared prerequisite. It does not establish global graph soundness by itself. A global theorem still needs an independently justified well-founded dependency order (or another non-circular foundation), and the benchmark's provisional edges must be replaced by audited witnesses before use.

SourceBinding fields are strings, not cryptographic verification. Digest authentication and source-revision resolution remain implementation-layer obligations.


## Selective recovery theorem (current extension)

`GATTS/Recovery.lean` now also states and proves:

- **Unaffected-prerequisite closure:** if an obligation is outside the downstream invalidation closure, none of its recorded prerequisites can be inside that closure.
- **Source disjointness:** an obligation cannot simultaneously be classified as inherited from the old certificate source and recertified from the replacement source.
- **Selective recovery soundness:** if each accepted obligation has the correct old-or-new certificate source, and both sources are sound for the same target proposition, then every accepted obligation satisfies that target.

These are logical kernel results conditional on the supplied graph and soundness hypotheses. They do not establish that the benchmark graph is complete, that a source digest is authentic, or that either Navier--Stokes estimate is true. The regression for the official-statement node tests only the current provisional graph.

A dependency cycle is not itself a proof of unsoundness, but cyclic derivations cannot be accepted as a foundation merely because all nodes cite one another. The next formal milestone is a well-founded proof order (or an explicitly trusted base set plus a sound cyclic fixed-point semantics), followed by source-derived dependency extraction.


## Well-founded selective recovery

`GATTS/WellFoundedRecovery.lean` adds the global recovery theorem. It requires:

1. A rank function from obligations to natural numbers.
2. Every prerequisite has strictly smaller rank than the dependent obligation.
3. The accepted set is dependency-closed.
4. Every accepted node carries a proof-carrying witness whose formal statement corresponds to its intended target.

Under these assumptions, strong induction on rank proves every accepted obligation's target. This closes the logical gap between local proof-carrying soundness and global graph soundness, without permitting circular proof dependencies.

The theorem is conditional on the supplied rank and witnesses. It does not infer a rank from arbitrary graph data, prove the benchmark edges complete, authenticate source digests, or verify the Navier--Stokes analysis. The earlier experimental graph is not yet accompanied by audited per-node proof witnesses, so the Clay endpoint remains ABSTAIN.

The first implementation intentionally avoids claiming that a generic cyclic graph can be certified. A cyclic graph must either be decomposed into independently grounded strongly connected components with an explicit sound fixed-point semantics, or rejected by the acyclic proof-order checker.

## Build

Requires Lean 4.19.0 and Lake.

```bash
cd formalization/GATTS-CMI
lake build
lake exe gatts_cmi
```

## Current verification status

Lean 4.19.0 has compiled the core modules (`Obligations`, `Benchmark`, `ClaimSemantics`, and `Recovery`) successfully in CI. The executable check then exposed a `ToString Disposition` issue in `Main.lean`; that rendering was changed to `reprStr`. CI run #48 passed both `lake build` and `lake exe gatts_cmi` on source commit `aaadce792e45cf579ef1d123635107875f08c816`. The subsequent commit updates documentation only; the executable and Lean source were unchanged. The next CI run should reconfirm the latest documentation head.

## Next milestones

1. Add a GitHub Actions workflow running `lake build`.
2. Pin the upstream manuscript and Lean source revisions used by the benchmark.
3. Extract exact propositions and hypotheses for both estimates.
4. Formalize implication/entailment checks between source and formal statements.
5. Strengthen selective recovery with proof-carrying dependency witnesses and executable finite-graph closure.
6. Add explicit proof-object provenance and a checked replacement-certificate path.
7. Add regression tests for stale workers, changed hypotheses, dependency cycles, corrupted provenance, and full-recomputation comparison.
7. Evaluate novelty against incremental proof maintenance, proof-carrying computation, build-system invalidation, and formal autoformalization literature.

## CBC cross-runtime conformance

The shared decision vectors are stored at `conformance/cbc_decisions.json` and mirrored in CAL at `tests/vectors/cbc_decisions.json`. The CAL pytest suite consumes the JSON vectors directly. The GATTS CI generator (`scripts/generate_cbc_lean_vectors.py`) reads the same JSON and emits Lean `example` proofs under `.lake/`; CI then runs `lake env lean .lake/CBCConformance.lean`. This makes the Lean compiler check the exact same vector cases as CAL rather than relying only on manually mirrored examples.

The vectors are intentionally small and adversarial. They check decision semantics only; they do not establish that a supplied proof, counterexample, numerical enclosure, calibration dataset, or evidence provenance is valid. Those are upstream evidence-verification obligations.

Current vector cases:
- State claim: PASS, FAIL, mixed-evidence ABSTAIN, empty-evidence INVALID_EVIDENCE.
- Universal guarantee: proof PASS, verified in-envelope counterexample FAIL, unresolved ABSTAIN, contradictory proof/witness INVALID_EVIDENCE, out-of-envelope OUT_OF_ENVELOPE.



## Kernel-checked dependency rank certificates

`GATTS/RankCertificate.lean` packages a proposed obligation ranking with a proof that every recorded dependency edge strictly decreases the rank. The rank producer can be external, but Lean checks the proof object before the certificate can be used by the global recovery theorem.

The current provisional benchmark graph has a concrete rank certificate: its endpoint has rank 1 and its two manuscript-level prerequisites have rank 0. A two-node directed-cycle regression proves that such a cycle cannot admit a strictly decreasing natural-number rank.

This is now paired with an executable finite-graph producer:

- `GATTS/RankChecker.lean` checks every edge in the supplied finite graph and proves that a successful Boolean check implies `RankedDependencyOrder`.
- `GATTS/TopologicalProducer.lean` implements a Kahn-style topological ranking producer over the declared finite obligation universe.
- `produceRankCertificate` turns the producer output into a `RankCertificate` only after the edge checker accepts it.
- Kernel-level regression theorems require the producer to construct a certificate for the benchmark DAG and reject the concrete two-node cycle.

The producer reports `none` when no remaining node is ready. This rejects cycles, and also rejects edges whose prerequisite is outside the declared universe. The checked rank certificate validates acyclicity only relative to the supplied graph and declared node universe; it does not establish graph completeness or source-level correctness of its edges.


## Executable topological rank production

The latest extension adds a finite Kahn-style ranking producer and connects its output to the kernel-checked rank certificate. The benchmark DAG and a two-node cyclic regression are evaluated as Lean theorems. The producer is not a proof-dependency extractor: the node universe and graph still need to be supplied and audited.

**Verification boundary:** the earlier CI run #48 passed the pre-rank-certificate core. The latest rank-checker and producer additions have not yet been confirmed by a CI run on their current commit. Do not treat the new theorems as compiler-verified until the current branch passes `lake build`.
