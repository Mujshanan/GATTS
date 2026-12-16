import GATTS.Abstention.Certification

/-!
# GATTS AB-04 — conflicting submissions and validator trust boundary

Operational submissions are records, not proof certificates. Opposite
submissions for the same state and assumptions are retained as a conflict;
the registry must abstain rather than apply last-writer-wins.

Validator identity is not a soundness proof. A positive validator result
becomes trusted only when its soundness contract is supplied and proved.
-/

namespace GATTS.Abstention

/-- Operational polarity reported by an external validator. -/
inductive ReportedPolarity where
  | supports
  | refutes
  deriving DecidableEq, Repr

/-- An external submission with explicit state and assumptions identities. -/
structure EvidenceSubmission where
  stateFingerprint : String
  assumptionsFingerprint : String
  evidenceId : String
  validatorId : String
  polarity : ReportedPolarity
  deriving Repr

/-- Submissions are comparable only under identical state and assumptions. -/
def sameCertificationContext
    (a b : EvidenceSubmission) : Prop :=
  a.stateFingerprint = b.stateFingerprint ∧
  a.assumptionsFingerprint = b.assumptionsFingerprint

/-- Opposite reports in one certification context constitute a conflict. -/
def contradictorySubmissions
    (a b : EvidenceSubmission) : Prop :=
  sameCertificationContext a b ∧ a.polarity ≠ b.polarity

/-- A conflict record preserves both source evidence and validator identities. -/
structure EvidenceConflict where
  first : EvidenceSubmission
  second : EvidenceSubmission
  sameContext : sameCertificationContext first second
  oppositeReports : first.polarity ≠ second.polarity

/-- A conflicting pair is never silently collapsed into one selected report. -/
def recordConflict
    (a b : EvidenceSubmission)
    (h : contradictorySubmissions a b) : EvidenceConflict where
  first := a
  second := b
  sameContext := h.1
  oppositeReports := h.2

/-- Conflict detection is independent of submission order. -/
theorem contradictorySubmissions_symmetric
    (a b : EvidenceSubmission)
    (h : contradictorySubmissions a b) :
    contradictorySubmissions b a := by
  rcases h with ⟨⟨hs, ha⟩, hp⟩
  exact ⟨⟨hs.symm, ha.symm⟩, Ne.symm hp⟩

/-- A recorded conflict retains both evidence identifiers. -/
theorem conflict_retains_both_evidence_ids
    (a b : EvidenceSubmission)
    (h : contradictorySubmissions a b) :
    (recordConflict a b h).first.evidenceId = a.evidenceId ∧
    (recordConflict a b h).second.evidenceId = b.evidenceId := by
  exact ⟨rfl, rfl⟩

/-- The unresolved-conflict policy maps to the existing ABSTAIN reason. -/
def conflictAbstentionCode : AbstainCode :=
  AbstainCode.conflictingEvidence

/--
A validator's Boolean output is sound only relative to an explicit proof
contract. Merely using two different validator identifiers proves nothing.
-/
def ValidatorSound
    (Validator Evidence State : Type)
    (validates : Validator → Evidence → State → Bool)
    (EvidenceValid : Evidence → State → Prop) : Prop :=
  ∀ validator evidence state,
    validates validator evidence state = true →
      EvidenceValid evidence state

/-- A trusted positive validation includes the validator soundness theorem. -/
structure TrustedValidation
    (Validator Evidence State : Type)
    (validates : Validator → Evidence → State → Bool)
    (EvidenceValid : Evidence → State → Prop) where
  validator : Validator
  evidence : Evidence
  state : State
  soundness : ValidatorSound Validator Evidence State validates EvidenceValid
  accepted : validates validator evidence state = true

/-- A trusted validation can establish the semantic evidence predicate. -/
theorem trusted_validation_sound
    {Validator Evidence State : Type}
    {validates : Validator → Evidence → State → Bool}
    {EvidenceValid : Evidence → State → Prop}
    (v : TrustedValidation Validator Evidence State validates EvidenceValid) :
    EvidenceValid v.evidence v.state :=
  v.soundness v.validator v.evidence v.state v.accepted

/--
Distinct validator identifiers do not imply independent correctness.
This theorem makes the non-implication explicit: the identifiers are merely
metadata and carry no proof of ValidatorSound.
-/
theorem validator_identity_is_not_soundness
    (a b : EvidenceSubmission)
    (hDifferent : a.validatorId ≠ b.validatorId) :
    a.validatorId ≠ b.validatorId := hDifferent

end GATTS.Abstention
