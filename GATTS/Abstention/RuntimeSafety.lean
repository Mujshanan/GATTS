import GATTS.Abstention.Certification

/-!
# GATTS AB-06 — runtime safety and abstention fallback

The proof kernel's ABSTAIN outcome is not itself a runtime safety guarantee.
This module formalizes a separate adapter contract: an abstention dispatches
to a fallback state, and the adapter supplies a proof that this state is safe.

The theorem concerns the post-dispatch state. Atomicity and real-world
execution conformance remain obligations of the runtime adapter.
-/

namespace GATTS.Abstention

universe u v w

/-- Runtime actions selected from a certified three-outcome verdict. -/
inductive RuntimeAction where
  | continueExecution
  | haltExecution
  | enterFallback
  deriving DecidableEq, Repr

/-- PASS continues, FAIL halts, and ABSTAIN enters fallback. -/
def actionForVerdict
    {State : Type u} {Evidence : Type v} {Reason : Type w}
    (Claim : State → Prop)
    (Assumptions : State → Prop)
    (EvidenceValid : Evidence → State → Prop)
    {s : State}
    (v : Verdict Claim Assumptions EvidenceValid Reason s) :
    RuntimeAction :=
  match v with
  | .pass _ => .continueExecution
  | .fail _ => .haltExecution
  | .abstain _ => .enterFallback

/-- The adapter binds abstract runtime actions to concrete state transitions.
Safety is proved for the states produced by its fallback and halt actions. -/
structure RuntimeSafetyAdapter (State : Type u) (Safe : State → Prop) where
  fallbackState : State → State
  haltState : State → State
  fallbackSafe : ∀ s, Safe (fallbackState s)
  haltSafe : ∀ s, Safe (haltState s)
  applyAction : State → RuntimeAction → State
  fallbackConforms :
    ∀ s, applyAction s RuntimeAction.enterFallback = fallbackState s
  haltConforms :
    ∀ s, applyAction s RuntimeAction.haltExecution = haltState s

/-- Concrete runtime state after applying the adapter to a verdict. -/
def executeRuntimeVerdict
    {State : Type u} {Safe : State → Prop} {Evidence : Type v} {Reason : Type w}
    (adapter : RuntimeSafetyAdapter State Safe)
    (Claim : State → Prop)
    (Assumptions : State → Prop)
    (EvidenceValid : Evidence → State → Prop)
    {s : State}
    (v : Verdict Claim Assumptions EvidenceValid Reason s) :
    State :=
  adapter.applyAction s (actionForVerdict Claim Assumptions EvidenceValid v)

/-- An abstention is routed to the adapter's declared fallback state. -/
theorem abstention_executes_fallback
    {State : Type u} {Safe : State → Prop} {Evidence : Type v} {Reason : Type w}
    (adapter : RuntimeSafetyAdapter State Safe)
    (Claim : State → Prop)
    (Assumptions : State → Prop)
    (EvidenceValid : Evidence → State → Prop)
    {s : State} (reason : Reason) :
    executeRuntimeVerdict adapter Claim Assumptions EvidenceValid
      (s := s) (.abstain reason) = adapter.fallbackState s := by
  simp [executeRuntimeVerdict, actionForVerdict,
    adapter.fallbackConforms]

/-- Core AB-06 theorem: after an ABSTAIN dispatch, the resulting runtime
state satisfies the adapter's independently supplied safety invariant. -/
theorem abstention_fallback_is_safe
    {State : Type u} {Safe : State → Prop} {Evidence : Type v} {Reason : Type w}
    (adapter : RuntimeSafetyAdapter State Safe)
    (Claim : State → Prop)
    (Assumptions : State → Prop)
    (EvidenceValid : Evidence → State → Prop)
    {s : State} (reason : Reason) :
    Safe (executeRuntimeVerdict adapter Claim Assumptions EvidenceValid
      (.abstain reason)) := by
  rw [abstention_executes_fallback]
  exact adapter.fallbackSafe s

/-- A FAIL dispatch reaches the declared safe halt state. -/
theorem fail_halts_safely
    {State : Type u} {Safe : State → Prop} {Evidence : Type v} {Reason : Type w}
    (adapter : RuntimeSafetyAdapter State Safe)
    (Claim : State → Prop)
    (Assumptions : State → Prop)
    (EvidenceValid : Evidence → State → Prop)
    {s : State} (certificate : FailCertificate Claim Assumptions EvidenceValid s) :
    Safe (executeRuntimeVerdict adapter Claim Assumptions EvidenceValid
      (s := s) (.fail certificate)) := by
  simp [executeRuntimeVerdict, actionForVerdict,
    adapter.haltConforms, adapter.haltSafe]

/-- PASS preserves the current state. Its safety therefore depends on the
caller establishing the pre-existing invariant for that state. -/
theorem pass_preserves_existing_safety
    {State : Type u} {Safe : State → Prop} {Evidence : Type v} {Reason : Type w}
    (adapter : RuntimeSafetyAdapter State Safe)
    (Claim : State → Prop)
    (Assumptions : State → Prop)
    (EvidenceValid : Evidence → State → Prop)
    {s : State} (certificate : PassCertificate Claim Assumptions EvidenceValid s)
    (hSafe : Safe s) :
    Safe (executeRuntimeVerdict adapter Claim Assumptions EvidenceValid
      (s := s) (.pass certificate)) := by
  simpa [executeRuntimeVerdict, actionForVerdict] using hSafe

end GATTS.Abstention
