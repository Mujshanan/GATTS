# GATTS research roadmap

## Phase 0 — migrated proof kernel
- Preserve the CBC, obligations, proof-carrying dependency, recovery, well-founded rank, and CMI benchmark modules.
- Reproduce Lean 4.19.0 build and executable checks in this repository.
- Keep the CMI dependency graph and source correspondence labels explicitly provisional until source-derived witnesses exist.

## Phase 1 — PRA-001 attestation and general adaptive computation

- Freeze the proof-search and three-valued attestation protocol in PRA-001.
- Formalize the GeneralizedProofRepair transition model and terminal-state invariants.
- Add typed proof/refutation fixtures, including bounded-domain and UNKNOWN cases.
- Keep external contract, axiom-audit, signature, nonce, and ledger checks as independently implemented predicates; do not model them as trusted proposer claims.

## Phase 1A — general adaptive computation
Define a problem-independent model with:
- claim and obligation identifiers;
- candidate computational actions;
- preconditions and resource costs;
- expected evidence products;
- admissible state transitions;
- termination, continuation, and abstention conditions.

The controller should be parameterized by a policy. A policy proposes actions; it does not certify their results.

## Phase 2 — resource allocation
Introduce explicit budgets for wall time, memory, compute, and tool calls. Compare adaptive allocation with fixed-budget and fixed-order baselines. Track both total cost and evidence quality.

## Phase 3 — evidence-aware adaptation
Use evidence state, uncertainty, dependency impact, and remaining budget to prioritize actions. Preserve the distinction between heuristic action selection and proof-producing verification.

## Phase 4 — proof-carrying composition
Connect GATTS to CAP through a versioned request/response envelope. Require proposition identity, source revision, proof artifact identity, checker identity, and declared assumptions. The formal proof object remains independently checked by CAP.

## Phase 5 — certification and domain applications
Use CAL as the independent evidence/provenance gate. Add AG-FEM and structural-engineering benchmarks after the core adaptive mechanisms have reproducible non-CMI results.

## Evaluation requirements
- Compare against fixed-budget, greedy, and exhaustive baselines where feasible.
- Report compute cost, success rate, unresolved rate, and invalidated-certificate rate.
- Include adversarial cases: stale evidence, changed hypotheses, dependency cycles, misleading solver convergence, incomplete graphs, and out-of-envelope inputs.
- Do not claim generality from a single CMI benchmark.
