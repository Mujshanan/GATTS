import GATTS.Abstention.Certification

/-!
# GATTS AB-02 — state-bound evidence provenance and invalidation

A certificate is indexed by the exact state it certifies. Reuse across a
transition requires an explicit preservation witness. An invalidating
transition cannot take the inherited path.

This module formalizes the logical transfer rule. It does not implement
cryptographic hashing, canonical serialization, or external evidence storage.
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
  (Invalidates : State → State → Prop)

/--
A preservation witness for a transition from an old state to a new state.
It explicitly transports assumptions, evidence validity, and both possible
claim polarities. Each field is a proof obligation, not a hash comparison.
-/
structure PreservationWitness (oldState newState : State) where
  assumptionsBack :
    Assumptions newState → Assumptions oldState
  evidenceForward :
    ∀ e, EvidenceValid e oldState → EvidenceValid e newState
  claimForward :
    Claim oldState → Claim newState
  refutationForward :
    ¬ Claim oldState → ¬ Claim newState

/-- Transfer a PASS certificate only with a preservation witness. -/
def inheritPass
    {oldState newState : State}
    (oldCert : PassCertificate Claim Assumptions EvidenceValid oldState)
    (preservation : PreservationWitness Claim Assumptions EvidenceValid
      oldState newState) :
    PassCertificate Claim Assumptions EvidenceValid newState where
  evidence := oldCert.evidence
  evidence_valid := preservation.evidenceForward
    oldCert.evidence oldCert.evidence_valid
  establishes := by
    intro hAssumptions hEvidence
    exact preservation.claimForward
      (oldCert.establishes (preservation.assumptionsBack hAssumptions)
        oldCert.evidence_valid)

/-- Transfer a FAIL certificate only with a preservation witness. -/
def inheritFail
    {oldState newState : State}
    (oldCert : FailCertificate Claim Assumptions EvidenceValid oldState)
    (preservation : PreservationWitness Claim Assumptions EvidenceValid
      oldState newState) :
    FailCertificate Claim Assumptions EvidenceValid newState where
  evidence := oldCert.evidence
  evidence_valid := preservation.evidenceForward
    oldCert.evidence oldCert.evidence_valid
  refutes := by
    intro hAssumptions hEvidence hClaim
    exact (preservation.refutationForward
      (oldCert.refutes (preservation.assumptionsBack hAssumptions)
        oldCert.evidence_valid)) hClaim

/--
ASTT disposition for evidence across a state transition.

Inherited requires both a proof that the transition is not invalidating
and a proof that the certificate's semantics are preserved.

Re-certification and withdrawal are explicit alternatives.
-/
inductive EvidenceDisposition (oldState newState : State) where
  | inherited
      (notInvalidating : ¬ Invalidates oldState newState)
      (preservation : PreservationWitness Claim Assumptions EvidenceValid
        oldState newState) :
      EvidenceDisposition Claim Assumptions EvidenceValid Invalidates Reason
        oldState newState
  | recertificationRequired (reason : Reason) :
      EvidenceDisposition Claim Assumptions EvidenceValid Invalidates Reason
        oldState newState
  | withdrawn (reason : Reason) :
      EvidenceDisposition Claim Assumptions EvidenceValid Invalidates Reason
        oldState newState

def isInherited
    (d : EvidenceDisposition Claim Assumptions EvidenceValid Invalidates Reason
      oldState newState) : Prop :=
  match d with
  | .inherited _ _ => True
  | _ => False

def isRecertificationRequired
    (d : EvidenceDisposition Claim Assumptions EvidenceValid Invalidates Reason
      oldState newState) : Prop :=
  match d with
  | .recertificationRequired _ => True
  | _ => False

def isWithdrawn
    (d : EvidenceDisposition Claim Assumptions EvidenceValid Invalidates Reason
      oldState newState) : Prop :=
  match d with
  | .withdrawn _ => True
  | _ => False

/-- An invalidating transition cannot be assigned the inherited disposition. -/
theorem invalidation_blocks_inheritance
    (d : EvidenceDisposition Claim Assumptions EvidenceValid Invalidates Reason
      oldState newState)
    (hInvalid : Invalidates oldState newState) :
    ¬ isInherited Claim Assumptions EvidenceValid Invalidates Reason d := by
  cases d with
  | inherited hNotInvalid _ =>
      exact hNotInvalid hInvalid
  | recertificationRequired _ =>
      simp [isInherited]
  | withdrawn _ =>
      simp [isInherited]

/-- Only the inherited disposition transports an old PASS certificate. -/
def applyPassDisposition
    {oldState newState : State}
    (oldCert : PassCertificate Claim Assumptions EvidenceValid oldState)
    (d : EvidenceDisposition Claim Assumptions EvidenceValid Invalidates Reason
      oldState newState) :
    Option (PassCertificate Claim Assumptions EvidenceValid newState) :=
  match d with
  | .inherited _ preservation => some (inheritPass Claim Assumptions
      EvidenceValid oldCert preservation)
  | .recertificationRequired _ => none
  | .withdrawn _ => none

/-- An invalidating transition yields no inherited PASS certificate. -/
theorem invalidation_blocks_pass_transfer
    {oldState newState : State}
    (oldCert : PassCertificate Claim Assumptions EvidenceValid oldState)
    (d : EvidenceDisposition Claim Assumptions EvidenceValid Invalidates Reason
      oldState newState)
    (hInvalid : Invalidates oldState newState) :
    applyPassDisposition Claim Assumptions EvidenceValid Invalidates Reason
      oldCert d = none := by
  cases d with
  | inherited hNotInvalid _ =>
      exact False.elim (hNotInvalid hInvalid)
  | recertificationRequired _ =>
      rfl
  | withdrawn _ =>
      rfl

/-- Only the inherited disposition transports an old FAIL certificate. -/
def applyFailDisposition
    {oldState newState : State}
    (oldCert : FailCertificate Claim Assumptions EvidenceValid oldState)
    (d : EvidenceDisposition Claim Assumptions EvidenceValid Invalidates Reason
      oldState newState) :
    Option (FailCertificate Claim Assumptions EvidenceValid newState) :=
  match d with
  | .inherited _ preservation => some (inheritFail Claim Assumptions
      EvidenceValid oldCert preservation)
  | .recertificationRequired _ => none
  | .withdrawn _ => none

/-- An invalidating transition yields no inherited FAIL certificate. -/
theorem invalidation_blocks_fail_transfer
    {oldState newState : State}
    (oldCert : FailCertificate Claim Assumptions EvidenceValid oldState)
    (d : EvidenceDisposition Claim Assumptions EvidenceValid Invalidates Reason
      oldState newState)
    (hInvalid : Invalidates oldState newState) :
    applyFailDisposition Claim Assumptions EvidenceValid Invalidates Reason
      oldCert d = none := by
  cases d with
  | inherited hNotInvalid _ =>
      exact False.elim (hNotInvalid hInvalid)
  | recertificationRequired _ =>
      rfl
  | withdrawn _ =>
      rfl

/--
The operational fingerprint is metadata. Equality of fingerprints is
not used as a substitute for the preservation witness above.
-/
structure StateFingerprint where
  algorithm : String
  canonicalizationVersion : String
  digest : String
  deriving Repr, DecidableEq

/-- A provenance record binds evidence metadata to a state fingerprint. -/
structure EvidenceProvenance where
  evidenceId : String
  stateFingerprint : StateFingerprint
  sourceId : String
  sourceRevision : String
  validatorId : String
  validationRecordId : String
  deriving Repr

/--
Matching fingerprints are a necessary operational check for direct reuse.
The implementation must separately authenticate the canonicalization and
digest computation.
-/
def fingerprintMatches
    (provenance : EvidenceProvenance)
    (current : StateFingerprint) : Prop :=
  provenance.stateFingerprint = current

theorem changed_fingerprint_blocks_direct_reuse
    (provenance : EvidenceProvenance)
    (current : StateFingerprint)
    (hChanged : provenance.stateFingerprint ≠ current) :
    ¬ fingerprintMatches provenance current := by
  exact hChanged

end GATTS.Abstention
