import GATTS.RankChecker
import GATTS.Abstention.Certification

/-!
# GATTS AB-05 — finite well-founded proof-carrying certification

The finite obligation universe is enumerated explicitly. A PASS decision is
constructed only from the global rank-induction theorem. A FAIL decision
requires an explicit refutation. Every remaining node ABSTAINS.

This module certifies the encoded finite graph and supplied proof witnesses;
it does not establish that the graph completely models an external problem.
-/

namespace GATTS.CMI

open GATTS.Abstention

/-- Exhaustive finite inventory of the current CMI benchmark obligations. -/
def allObligations : List Obligation :=
  [ .officialStatement
  , .inverseEstimatePaper_m4
  , .inverseEstimateLean_m5
  , .pressureFluxPaper
  , .pressureFluxUpstreamLean
  , .pressureFluxCompanionLean
  , .finalCMIEndpoint
  ]

/-- Every declared obligation occurs in the finite inventory. -/
theorem obligation_mem_all (o : Obligation) : o ∈ allObligations := by
  cases o <;> simp [allObligations]

/-- A per-node three-way result. PASS and FAIL carry propositions; ABSTAIN
carries a typed reason and makes no truth assertion. -/
inductive FiniteNodeOutcome (Target : Obligation → Prop) (o : Obligation)
where
  | pass : Target o → FiniteNodeOutcome Target o
  | fail : ¬ Target o → FiniteNodeOutcome Target o
  | abstain : AbstainCode → FiniteNodeOutcome Target o

/-- The complete proof-carrying input for one finite dependency graph. -/
structure FiniteWellFoundedCertificate
    (G : DependencyGraph) (Target : Obligation → Prop) where
  accepted : List Obligation
  dependencyClosed : DependencyClosed G accepted
  rankCertificate : RankCertificate G
  localCertificates :
    ∀ o, o ∈ accepted → ProofCarryingObligation Target G o

/-- The central finite well-founded theorem: every accepted node is true. -/
theorem finite_well_founded_pass_sound
    {G : DependencyGraph} {Target : Obligation → Prop}
    (c : FiniteWellFoundedCertificate G Target) :
    ∀ o, o ∈ c.accepted → Target o :=
  rank_certificate_selective_recovery_sound
    c.rankCertificate c.accepted c.dependencyClosed Target
    c.localCertificates

/-- A node's decision is derived from the global proof, an explicit
refutation, or otherwise an abstention. Missing proof is never converted
into FAIL. -/
def finiteNodeDecision
    {G : DependencyGraph} {Target : Obligation → Prop}
    (c : FiniteWellFoundedCertificate G Target)
    (refutations : ∀ o, Option (¬ Target o))
    (o : Obligation) : FiniteNodeOutcome Target o :=
  if hAccepted : o ∈ c.accepted then
    .pass (finite_well_founded_pass_sound c o hAccepted)
  else
    match refutations o with
    | some hRefutes => .fail hRefutes
    | none => .abstain AbstainCode.incompleteProof

/-- The decision procedure always returns exactly one of its three
constructors; the result type prevents a fourth, implicit state. -/
theorem finite_decision_is_exhaustive
    {G : DependencyGraph} {Target : Obligation → Prop}
    (c : FiniteWellFoundedCertificate G Target)
    (refutations : ∀ o, Option (¬ Target o))
    (o : Obligation) :
    (∃ h, finiteNodeDecision c refutations o = .pass h) ∨
    (∃ h, finiteNodeDecision c refutations o = .fail h) ∨
    (∃ reason, finiteNodeDecision c refutations o = .abstain reason) := by
  unfold finiteNodeDecision
  split <;> rename_i h
  · exact Or.inl ⟨_, rfl⟩
  · cases refutations o with
    | none => exact Or.inr (Or.inr ⟨_, rfl⟩)
    | some hRefutes => exact Or.inr (Or.inl ⟨_, rfl⟩)

/-- No accepted node can be assigned FAIL: its graph proof establishes
Target, contradicting any supplied refutation. -/
theorem accepted_node_cannot_be_fail
    {G : DependencyGraph} {Target : Obligation → Prop}
    (c : FiniteWellFoundedCertificate G Target)
    (refutations : ∀ o, Option (¬ Target o))
    {o : Obligation} (hAccepted : o ∈ c.accepted) :
    ∀ h : ¬ Target o,
      finiteNodeDecision c refutations o ≠ .fail h := by
  intro hRefutes hDecision
  have hTarget : Target o := finite_well_founded_pass_sound c o hAccepted
  exact hRefutes hTarget

/-- Finite coverage: the decision function is defined for every obligation
in the declared universe, not just nodes that happened to be accepted. -/
theorem finite_inventory_has_decision
    {G : DependencyGraph} {Target : Obligation → Prop}
    (c : FiniteWellFoundedCertificate G Target)
    (refutations : ∀ o, Option (¬ Target o)) :
    ∀ o ∈ allObligations, Nonempty (FiniteNodeOutcome Target o) := by
  intro o _
  exact ⟨finiteNodeDecision c refutations o⟩

end GATTS.CMI
