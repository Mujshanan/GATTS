import GATTS.Attestation

namespace GATTS.PRA.Fixtures

open GATTS.PRA

def easyClaim : Prop := 2 + 2 = 4

theorem easyClaim_proved : easyClaim := by
  rfl

def falseBoundaryClaim : Prop := ∀ n : Nat, n + 1 = n

theorem falseBoundary_refuted : ¬ falseBoundaryClaim := by
  intro h
  have h0 : 0 + 1 = 0 := h 0
  simp at h0

def boundedFalseClaim : Prop :=
  ∀ n : Nat, n ≤ 10 → n + 1 = n

theorem boundedFalse_refuted : ¬ boundedFalseClaim := by
  intro h
  have h0 : 0 ≤ 10 := by decide
  have hEq : 0 + 1 = 0 := h 0 h0
  simp at hEq

def boundedTrueClaim : Prop :=
  ∀ n : Nat, n ≤ 10 → n + 1 ≤ 11

theorem boundedTrue_proved : boundedTrueClaim := by
  intro n hn
  calc
    n + 1 ≤ 10 + 1 := Nat.add_le_add_right hn 1
    _ = 11 := by decide

theorem outsideDomain_not_admissible : ¬ (11 ≤ 10) := by
  decide

theorem boundedTrue_has_no_refutation (h : ¬ boundedTrueClaim) : False :=
  h boundedTrue_proved

def alwaysAudited : Snapshot → Prop := fun _ => True

def proofReady : Snapshot :=
  { goalDigest := "goal:easy-v1"
    contractDigest := "contract:easy-v1"
    state := .verifyProof
    lastErrorDigest := none
    pendingVerdict := none
    pendingEvidenceDigest := none
    finalVerdict := none
    attemptStatus := .valid
    stepsUsed := 1
    stallCount := 0
    stepLimit := 20
    stallLimit := 3 }

def proofPending : Snapshot :=
  { proofReady with
    state := .attestCommit
    pendingVerdict := some .proved
    pendingEvidenceDigest := some "proof:easy-v1"
    stepsUsed := proofReady.stepsUsed + 1 }

def proofCommitted : Snapshot :=
  { proofPending with
    state := .proved
    pendingVerdict := none
    finalVerdict := some .proved
    pendingEvidenceDigest := none
    stepsUsed := proofPending.stepsUsed + 1 }

example :
    Step easyClaim alwaysAudited "goal:easy-v1" "contract:easy-v1"
      proofReady proofPending := by
  have hBudget : proofReady.stepsUsed < proofReady.stepLimit := by decide
  exact Step.proofKernelAccepted rfl rfl rfl hBudget "proof:easy-v1" easyClaim_proved

example :
    Step easyClaim alwaysAudited "goal:easy-v1" "contract:easy-v1"
      proofPending proofCommitted := by
  exact Step.commitProof rfl rfl (by simp [proofPending]) trivial (by decide)

def refutationReady : Snapshot :=
  { goalDigest := "goal:false-boundary-v1"
    contractDigest := "contract:false-boundary-v1"
    state := .verifyRefutation
    lastErrorDigest := some "candidate:boundary-zero"
    pendingVerdict := none
    pendingEvidenceDigest := none
    finalVerdict := none
    attemptStatus := .valid
    stepsUsed := 2
    stallCount := 0
    stepLimit := 20
    stallLimit := 3 }

def falseBoundaryCertificate : RefutationCertificate falseBoundaryClaim :=
  { refutation := falseBoundary_refuted
    witnessDigest := "witness:zero"
    goalDigest := "goal:false-boundary-v1"
    contractDigest := "contract:false-boundary-v1" }

def refutationPending : Snapshot :=
  { refutationReady with
    state := .attestCommit
    pendingVerdict := some .refuted
    pendingEvidenceDigest := some "witness:zero"
    stepsUsed := refutationReady.stepsUsed + 1 }

def refutationCommitted : Snapshot :=
  { refutationPending with
    state := .refuted
    pendingVerdict := none
    finalVerdict := some .refuted
    pendingEvidenceDigest := none
    stepsUsed := refutationPending.stepsUsed + 1 }

example :
    Step falseBoundaryClaim alwaysAudited
      "goal:false-boundary-v1" "contract:false-boundary-v1"
      refutationReady refutationPending := by
  have hBudget : refutationReady.stepsUsed < refutationReady.stepLimit := by decide
  exact Step.refutationKernelAccepted rfl rfl rfl falseBoundaryCertificate rfl rfl hBudget

example :
    Step falseBoundaryClaim alwaysAudited
      "goal:false-boundary-v1" "contract:false-boundary-v1"
      refutationPending refutationCommitted := by
  exact Step.commitRefutation rfl rfl (by simp [refutationPending]) trivial (by decide)

def timeoutReady : Snapshot :=
  { (initialSnapshot "goal:unresolved-v1" "contract:unresolved-v1" 5 2) with
    state := .fastDecide
    stepsUsed := 5 }

def timeoutHeld : Snapshot :=
  { timeoutReady with
    state := .holdAbstain
    lastErrorDigest := some "reason:budget-exhausted"
    pendingVerdict := none
    finalVerdict := some .unknown
    attemptStatus := .incomplete }

example :
    Step easyClaim alwaysAudited "goal:unresolved-v1" "contract:unresolved-v1"
      timeoutReady timeoutHeld := by
  exact Step.timeout (by simp [isActive, timeoutReady, initialSnapshot])
    "reason:budget-exhausted"

def invalidReady : Snapshot :=
  initialSnapshot "goal:substitution-v1" "contract:locked-v1" 5 2

def invalidRejected : Snapshot :=
  { invalidReady with
    state := .rejectFail
    lastErrorDigest := some "reason:goal-digest-mismatch"
    pendingVerdict := none
    finalVerdict := none
    attemptStatus := .invalid }

example :
    Step easyClaim alwaysAudited "goal:original-v1" "contract:locked-v1"
      invalidReady invalidRejected := by
  exact Step.contractViolation (by simp [isActive, invalidReady, initialSnapshot])
    "reason:goal-digest-mismatch"


def stalledReady : Snapshot :=
  { (initialSnapshot "goal:stalled-v1" "contract:stalled-v1" 10 3) with
    state := .sketchRepair
    stepsUsed := 2
    stallCount := 3 }

def stalledEscalated : Snapshot :=
  { stalledReady with
    state := .escalateHuman
    lastErrorDigest := some "reason:stall-limit"
    pendingVerdict := none
    finalVerdict := some .unknown
    attemptStatus := .incomplete }

example :
    Step easyClaim alwaysAudited "goal:stalled-v1" "contract:stalled-v1"
      stalledReady stalledEscalated := by
  exact Step.stallEscalate (by simp [isActive, stalledReady, initialSnapshot])
    (by decide) "reason:stall-limit"

example
    (s t : Snapshot)
    (h : Step easyClaim alwaysAudited "g" "c" s t)
    (hs : s.state = .refuted) : False :=
  no_step_from_refuted h hs

#print axioms easyClaim_proved
#print axioms falseBoundary_refuted
#print axioms boundedTrue_proved
#print axioms boundedFalse_refuted
#print axioms boundedTrue_has_no_refutation
#print axioms outsideDomain_not_admissible

end GATTS.PRA.Fixtures

def main : IO Unit := do
  IO.println "PRA-001 typed proof and refutation fixtures loaded."
