import Std

namespace GATTS.PRA

inductive ClaimVerdict where
  | proved
  | refuted
  | unknown
  deriving DecidableEq, Repr

inductive AttemptStatus where
  | valid
  | incomplete
  | invalid
  deriving DecidableEq, Repr

inductive State where
  | admission
  | fastDecide
  | falsify
  | verifyProof
  | verifyRefutation
  | sketchRepair
  | llmRepair
  | attestCommit
  | proved
  | refuted
  | holdAbstain
  | rejectFail
  | escalateHuman
  deriving DecidableEq, Repr

def isActive : State → Prop
  | .admission => True
  | .fastDecide => True
  | .falsify => True
  | .verifyProof => True
  | .verifyRefutation => True
  | .sketchRepair => True
  | .llmRepair => True
  | .attestCommit => True
  | _ => False

structure Snapshot where
  goalDigest : String
  contractDigest : String
  state : State
  lastErrorDigest : Option String
  pendingVerdict : Option ClaimVerdict
  finalVerdict : Option ClaimVerdict
  attemptStatus : AttemptStatus
  stepsUsed : Nat
  stallCount : Nat
  stepLimit : Nat
  stallLimit : Nat
  deriving DecidableEq, Repr

structure RefutationCertificate (Claim : Prop) where
  /-- Kernel-checkable proof that the exact proposition is false. -/
  refutation : ¬ Claim
  /-- Provenance identifiers; authenticity is checked by the external audit. -/
  witnessDigest : String
  goalDigest : String
  contractDigest : String

/-- Rebuild a snapshot without relying on proposer-controlled record updates. -/
def replaceSnapshot (s : Snapshot) (state : State)
    (lastErrorDigest : Option String)
    (pendingVerdict finalVerdict : Option ClaimVerdict)
    (attemptStatus : AttemptStatus)
    (stepsUsed stallCount : Nat) : Snapshot :=
  { goalDigest := s.goalDigest
    contractDigest := s.contractDigest
    state := state
    lastErrorDigest := lastErrorDigest
    pendingVerdict := pendingVerdict
    finalVerdict := finalVerdict
    attemptStatus := attemptStatus
    stepsUsed := stepsUsed
    stallCount := stallCount
    stepLimit := s.stepLimit
    stallLimit := s.stallLimit }

def initialSnapshot (goalDigest contractDigest : String)
    (stepLimit stallLimit : Nat) : Snapshot :=
  { goalDigest := goalDigest
    contractDigest := contractDigest
    state := .admission
    lastErrorDigest := none
    pendingVerdict := none
    finalVerdict := none
    attemptStatus := .valid
    stepsUsed := 0
    stallCount := 0
    stepLimit := stepLimit
    stallLimit := stallLimit }

/--
Step is parameterized by the exact proposition and an external audit predicate.
The predicate is deliberately explicit: this state machine does not pretend to
implement signature, environment, axiom-closure, or ledger checks. A deployment
must pin the predicate to its independently implemented policy.
-/
inductive Step (Claim : Prop) (AuditAccepted : Snapshot → Prop)
    (goalDigest contractDigest : String) : Snapshot → Snapshot → Prop where

  | admit {s : Snapshot}
      (hState : s.state = .admission)
      (hGoal : s.goalDigest = goalDigest)
      (hContract : s.contractDigest = contractDigest)
      (hBudget : s.stepsUsed < s.stepLimit) :
      Step Claim AuditAccepted goalDigest contractDigest s
        replaceSnapshot s .fastDecide s.lastErrorDigest s.pendingVerdict s.finalVerdict s.attemptStatus (s.stepsUsed + 1) s.stallCount

  | routeFalsifier {s : Snapshot}
      (hState : s.state = .fastDecide)
      (hBudget : s.stepsUsed < s.stepLimit) :
      Step Claim AuditAccepted goalDigest contractDigest s
        replaceSnapshot s .falsify s.lastErrorDigest s.pendingVerdict s.finalVerdict s.attemptStatus (s.stepsUsed + 1) s.stallCount

  | falsifierNoHit {s : Snapshot}
      (hState : s.state = .falsify)
      (hBudget : s.stepsUsed < s.stepLimit) :
      Step Claim AuditAccepted goalDigest contractDigest s
        replaceSnapshot s .sketchRepair s.lastErrorDigest s.pendingVerdict s.finalVerdict s.attemptStatus (s.stepsUsed + 1) s.stallCount

  /-- A falsifier output is only a candidate until the refutation verifier checks it. -/
  | candidateRefutation {s : Snapshot}
      (hState : s.state = .falsify)
      (candidateDigest : String)
      (hBudget : s.stepsUsed < s.stepLimit) :
      Step Claim AuditAccepted goalDigest contractDigest s
        replaceSnapshot s .verifyRefutation (some candidateDigest) s.pendingVerdict s.finalVerdict s.attemptStatus (s.stepsUsed + 1) s.stallCount

  /-- Every proposer emits only a candidate proof; none can commit it. -/
  | candidateProof {s : Snapshot}
      (hState : s.state = .fastDecide ∨
        s.state = .sketchRepair ∨ s.state = .llmRepair)
      (hBudget : s.stepsUsed < s.stepLimit) :
      Step Claim AuditAccepted goalDigest contractDigest s
        replaceSnapshot s .verifyProof s.lastErrorDigest s.pendingVerdict s.finalVerdict s.attemptStatus (s.stepsUsed + 1) s.stallCount

  | proofRejected {s : Snapshot}
      (hState : s.state = .verifyProof)
      (errorDigest : String)
      (hBudget : s.stepsUsed < s.stepLimit) :
      Step Claim AuditAccepted goalDigest contractDigest s
        replaceSnapshot s .sketchRepair (some errorDigest) s.pendingVerdict s.finalVerdict s.attemptStatus (s.stepsUsed + 1) s.stallCount

  | refutationRejected {s : Snapshot}
      (hState : s.state = .verifyRefutation)
      (errorDigest : String)
      (hBudget : s.stepsUsed < s.stepLimit) :
      Step Claim AuditAccepted goalDigest contractDigest s
        replaceSnapshot s .sketchRepair (some errorDigest) s.pendingVerdict s.finalVerdict s.attemptStatus (s.stepsUsed + 1) s.stallCount

  | repairToLLM {s : Snapshot}
      (hState : s.state = .sketchRepair)
      (hBudget : s.stepsUsed < s.stepLimit) :
      Step Claim AuditAccepted goalDigest contractDigest s
        replaceSnapshot s .llmRepair s.lastErrorDigest s.pendingVerdict s.finalVerdict s.attemptStatus (s.stepsUsed + 1) s.stallCount

  /--
  A proof term has the exact Lean proposition as its type. It enters a pending
  state; final admission still requires the external audit predicate.
  -/
  | proofKernelAccepted {s : Snapshot}
      (hState : s.state = .verifyProof)
      (hGoal : s.goalDigest = goalDigest)
      (hContract : s.contractDigest = contractDigest)
      (hBudget : s.stepsUsed < s.stepLimit)
      (proof : Claim) :
      Step Claim AuditAccepted goalDigest contractDigest s
        replaceSnapshot s .attestCommit s.lastErrorDigest (some .proved) s.finalVerdict s.attemptStatus (s.stepsUsed + 1) s.stallCount

  /--
  A refutation must be a Lean proof of not Claim. A digest or failed test alone
  cannot construct this transition. Claim must encode all domain assumptions.
  -/
  | refutationKernelAccepted {s : Snapshot}
      (hState : s.state = .verifyRefutation)
      (hGoal : s.goalDigest = goalDigest)
      (hContract : s.contractDigest = contractDigest)
      (certificate : RefutationCertificate Claim)
      (hCertificateGoal : certificate.goalDigest = goalDigest)
      (hCertificateContract : certificate.contractDigest = contractDigest)
      (hBudget : s.stepsUsed < s.stepLimit) :
      Step Claim AuditAccepted goalDigest contractDigest s
        replaceSnapshot s .attestCommit s.lastErrorDigest (some .refuted) s.finalVerdict s.attemptStatus (s.stepsUsed + 1) s.stallCount

  | commitProof {s : Snapshot}
      (hState : s.state = .attestCommit)
      (hPending : s.pendingVerdict = some .proved)
      (hAudit : AuditAccepted s)
      (hBudget : s.stepsUsed < s.stepLimit) :
      Step Claim AuditAccepted goalDigest contractDigest s
        replaceSnapshot s .proved s.lastErrorDigest none (some .proved) .valid (s.stepsUsed + 1) s.stallCount

  | commitRefutation {s : Snapshot}
      (hState : s.state = .attestCommit)
      (hPending : s.pendingVerdict = some .refuted)
      (hAudit : AuditAccepted s)
      (hBudget : s.stepsUsed < s.stepLimit) :
      Step Claim AuditAccepted goalDigest contractDigest s
        replaceSnapshot s .refuted s.lastErrorDigest none (some .refuted) .valid (s.stepsUsed + 1) s.stallCount

  /-- Contract/security failure invalidates the attempt, not the mathematical claim. -/
  | contractViolation {s : Snapshot}
      (hActive : isActive s.state)
      (reasonDigest : String) :
      Step Claim AuditAccepted goalDigest contractDigest s
        replaceSnapshot s .rejectFail (some reasonDigest) none none .invalid s.stepsUsed s.stallCount

  | timeout {s : Snapshot}
      (hActive : isActive s.state)
      (reasonDigest : String) :
      Step Claim AuditAccepted goalDigest contractDigest s
        replaceSnapshot s .holdAbstain (some reasonDigest) none (some .unknown) .incomplete s.stepsUsed s.stallCount

  | stallObserved {s : Snapshot}
      (hActive : isActive s.state)
      (hBudget : s.stepsUsed < s.stepLimit) :
      Step Claim AuditAccepted goalDigest contractDigest s
        replaceSnapshot s s.state s.lastErrorDigest s.pendingVerdict s.finalVerdict s.attemptStatus (s.stepsUsed + 1) (s.stallCount + 1)

  | stallEscalate {s : Snapshot}
      (hActive : isActive s.state)
      (hStalled : s.stallCount ≥ s.stallLimit)
      (reasonDigest : String) :
      Step Claim AuditAccepted goalDigest contractDigest s
        {s with state := .escalateHuman
          lastErrorDigest := some reasonDigest
          pendingVerdict := none
          finalVerdict := some .unknown
          attemptStatus := .incomplete}

theorem no_step_from_proved
    {Claim : Prop} {AuditAccepted : Snapshot → Prop}
    {goalDigest contractDigest : String} {s t : Snapshot}
    (h : Step Claim AuditAccepted goalDigest contractDigest s t)
    (hs : s.state = .proved) : False := by
  cases h <;> simp_all [isActive]

theorem no_step_from_refuted
    {Claim : Prop} {AuditAccepted : Snapshot → Prop}
    {goalDigest contractDigest : String} {s t : Snapshot}
    (h : Step Claim AuditAccepted goalDigest contractDigest s t)
    (hs : s.state = .refuted) : False := by
  cases h <;> simp_all [isActive]

theorem no_step_from_rejectFail
    {Claim : Prop} {AuditAccepted : Snapshot → Prop}
    {goalDigest contractDigest : String} {s t : Snapshot}
    (h : Step Claim AuditAccepted goalDigest contractDigest s t)
    (hs : s.state = .rejectFail) : False := by
  cases h <;> simp_all [isActive]

theorem no_step_from_holdAbstain
    {Claim : Prop} {AuditAccepted : Snapshot → Prop}
    {goalDigest contractDigest : String} {s t : Snapshot}
    (h : Step Claim AuditAccepted goalDigest contractDigest s t)
    (hs : s.state = .holdAbstain) : False := by
  cases h <;> simp_all [isActive]

theorem no_step_from_escalateHuman
    {Claim : Prop} {AuditAccepted : Snapshot → Prop}
    {goalDigest contractDigest : String} {s t : Snapshot}
    (h : Step Claim AuditAccepted goalDigest contractDigest s t)
    (hs : s.state = .escalateHuman) : False := by
  cases h <;> simp_all [isActive]

theorem rejectFail_has_no_claim_verdict
    {Claim : Prop} {AuditAccepted : Snapshot → Prop}
    {goalDigest contractDigest : String} {s t : Snapshot}
    (h : Step Claim AuditAccepted goalDigest contractDigest s t)
    (ht : t.state = .rejectFail) :
    t.finalVerdict = none ∧ t.attemptStatus = .invalid := by
  cases h <;> simp_all

inductive GateVerdict where
  | fail
  | abstain
  | pass
  deriving DecidableEq, Repr

def gateRank : GateVerdict → Nat
  | .fail => 0
  | .abstain => 1
  | .pass => 2

def composeGate (left right : GateVerdict) : GateVerdict :=
  if gateRank left ≤ gateRank right then left else right

def composeAll (verdicts : List GateVerdict) : GateVerdict :=
  verdicts.foldl composeGate .pass

/-- A candidate mapping only; CAL admission remains independent. -/
def candidateGateVerdict : ClaimVerdict → GateVerdict
  | .proved => .pass
  | .refuted => .fail
  | .unknown => .abstain

end GATTS.PRA
