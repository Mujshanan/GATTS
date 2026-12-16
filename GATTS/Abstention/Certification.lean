import Lean

/-!
# GATTS abstention kernel — AB-01

The kernel separates a certification proposition from the system's ability
to establish it. PASS and FAIL carry state-indexed proof certificates.
ABSTAIN carries a reason and makes no truth assertion about the claim.

This module is intentionally domain-independent.
-/

namespace GATTS.Abstention

universe u v w

variable {State : Type u}
variable {Evidence : Type v}
variable {Reason : Type w}

variable
  (Claim : State → Prop)
  (Assumptions : State → Prop)
  (EvidenceValid : Evidence → State → Prop)

/-- A PASS certificate for one exact state. -/
structure PassCertificate (s : State) where
  evidence : Evidence
  evidence_valid : EvidenceValid evidence s
  establishes : Assumptions s → EvidenceValid evidence s → Claim s

/-- A FAIL certificate for one exact state. -/
structure FailCertificate (s : State) where
  evidence : Evidence
  evidence_valid : EvidenceValid evidence s
  refutes : Assumptions s → EvidenceValid evidence s → ¬ Claim s

/-- A three-outcome verdict indexed by the state being assessed. -/
inductive Verdict (s : State) where
  | pass : PassCertificate Claim Assumptions EvidenceValid s →
      Verdict Claim Assumptions EvidenceValid Reason s
  | fail : FailCertificate Claim Assumptions EvidenceValid s →
      Verdict Claim Assumptions EvidenceValid Reason s
  | abstain : Reason →
      Verdict Claim Assumptions EvidenceValid Reason s

def isPass :
    Verdict Claim Assumptions EvidenceValid Reason s → Prop
  | .pass _ => True
  | _ => False

def isFail :
    Verdict Claim Assumptions EvidenceValid Reason s → Prop
  | .fail _ => True
  | _ => False

def isAbstain :
    Verdict Claim Assumptions EvidenceValid Reason s → Prop
  | .abstain _ => True
  | _ => False

/-- Every issued PASS establishes the claim under the declared assumptions. -/
theorem pass_sound
    (v : Verdict Claim Assumptions EvidenceValid Reason s)
    (hA : Assumptions s) :
    isPass Claim Assumptions EvidenceValid Reason v →
    Claim s := by
  cases v with
  | pass cert =>
      intro _
      exact cert.establishes hA cert.evidence_valid
  | fail _ =>
      simp [isPass]
  | abstain _ =>
      simp [isPass]

/-- Every issued FAIL refutes the claim under the declared assumptions. -/
theorem fail_sound
    (v : Verdict Claim Assumptions EvidenceValid Reason s)
    (hA : Assumptions s) :
    isFail Claim Assumptions EvidenceValid Reason v →
    ¬ Claim s := by
  cases v with
  | pass _ =>
      simp [isFail]
  | fail cert =>
      intro _
      exact cert.refutes hA cert.evidence_valid
  | abstain _ =>
      simp [isFail]

/-- One verdict value cannot simultaneously be PASS and FAIL. -/
theorem verdict_exclusive
    (v : Verdict Claim Assumptions EvidenceValid Reason s) :
    ¬ (isPass Claim Assumptions EvidenceValid Reason v ∧
       isFail Claim Assumptions EvidenceValid Reason v) := by
  cases v <;> simp [isPass, isFail]

/--
Two valid certificates for the same state and assumptions cannot establish
opposite conclusions in Lean's consistent underlying logic.
-/
theorem certificate_conflict_impossible
    (p : PassCertificate Claim Assumptions EvidenceValid s)
    (f : FailCertificate Claim Assumptions EvidenceValid s)
    (hA : Assumptions s) :
    False := by
  have hp : Claim s := p.establishes hA p.evidence_valid
  have hf : ¬ Claim s := f.refutes hA f.evidence_valid
  exact hf hp

/-- An abstention is not a PASS assertion. -/
theorem abstain_not_pass
    (v : Verdict Claim Assumptions EvidenceValid Reason s)
    (h : isAbstain Claim Assumptions EvidenceValid Reason v) :
    ¬ isPass Claim Assumptions EvidenceValid Reason v := by
  cases v <;> simp [isAbstain, isPass] at *

/-- Machine-readable causes for an inconclusive certification attempt. -/
inductive AbstainCode where
  | missingEvidence
  | invalidAssumptions
  | outOfDomain
  | numericalUncertainty
  | solverTimeout
  | conflictingEvidence
  | staleCertificate
  | distributionShift
  | incompleteProof
  | monitorUnavailable
  | humanApprovalRequired
  | resourceLimit
  deriving DecidableEq, Repr

/--
Operational abstention metadata. The fingerprint is a reference to the
canonical state identity; it is not itself a proof of state equivalence.
-/
structure AbstainRecord where
  code : AbstainCode
  stateFingerprint : String
  explanation : String
  recoveryRequired : Bool
  deriving Repr

end GATTS.Abstention
