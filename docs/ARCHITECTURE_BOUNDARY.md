# GATTS architecture boundary

GATTS owns orchestration and adaptive allocation of work. It decides what task to attempt next, which method to invoke, how to allocate time/compute, whether to retry, and when to stop or request more evidence.

GATTS does **not** certify mathematical validity, reinterpret a CAP status as a proof, or issue CAL certification verdicts.

## Inputs and outputs

- Input: claim identity/version, typed obligations, available methods, resource budget, current evidence references and state.
- Output: scheduled actions, versioned requests to CAP or domain tools, retry/stop decisions, and evidence references for CAL evaluation.

## Boundary rules

1. GATTS may schedule CAP proof requests but cannot construct proof certificates on CAP's behalf.
2. GATTS may collect Lean/checker outputs but cannot override checker results.
3. GATTS may submit evidence to CAL but cannot manufacture or override a CAL verdict.
4. NOT_ESTABLISHED, timeout and unsupported work are non-conclusive; they are not mathematical counterexamples.
5. GATTS owns retries and budgets. CAP and CAL return structured outcomes and reasons.
6. GATTS stores protocol references and state; it does not own CAP proof internals or CAL certification policy.

The shared contract is [GATTS-CAP-CAL Protocol v1](https://github.com/Mujshanan/CAL/blob/architecture/three-layer-boundaries-v1/docs/integrations/GATTS_CAP_CAL_PROTOCOL_V1.md).
