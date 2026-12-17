import GATTS.Recovery
import GATTS.Abstention.StateLifecycle

/-!
# GATTS AB-03 — ASTT graph invalidation bridge

This module connects the existing dependency-closure recovery theory to the
state-indexed abstention/evidence lifecycle kernel.

A node snapshot identifies both an obligation and a revision. A graph
invalidation applies only when the same obligation is considered across
different revisions and that obligation lies in the dependency invalidation
closure.
-/

namespace GATTS.Abstention

universe u
variable {Evidence : Type u}

open GATTS.CMI

/-- A versioned snapshot of one proof obligation. -/
structure NodeSnapshot where
  revision : Nat
  obligation : Obligation
  deriving DecidableEq, Repr

/-- A dependency-graph invalidation between two snapshots of one node. -/
def graphInvalidates
    (G : DependencyGraph)
    (roots : List Obligation)
    (oldState newState : NodeSnapshot) : Prop :=
  oldState.obligation = newState.obligation ∧
  oldState.revision ≠ newState.revision ∧
  Affected G roots newState.obligation

/--
If a node lies in the ASTT invalidation closure and its revision changes,
its old certificate cannot receive the inherited disposition.
-/
theorem affected_node_blocks_inheritance
    (Claim : NodeSnapshot → Prop)
    (Assumptions : NodeSnapshot → Prop)
    (EvidenceValid : Evidence → NodeSnapshot → Prop)
    (Reason : Type)
    (G : DependencyGraph)
    (roots : List Obligation)
    {oldState newState : NodeSnapshot}
    (d : EvidenceDisposition Claim Assumptions EvidenceValid
      (graphInvalidates G roots) Reason oldState newState)
    (hSameNode : oldState.obligation = newState.obligation)
    (hRevisionChanged : oldState.revision ≠ newState.revision)
    (hAffected : Affected G roots newState.obligation) :
    ¬ isInherited Claim Assumptions EvidenceValid
      (graphInvalidates G roots) Reason d := by
  exact invalidation_blocks_inheritance Claim Assumptions EvidenceValid
    (graphInvalidates G roots) Reason d
    ⟨hSameNode, hRevisionChanged, hAffected⟩

/--
Invalidation propagates from an affected prerequisite to every dependent
node, then blocks inheritance for that dependent's changed snapshot.
-/
theorem affected_prerequisite_blocks_dependent_inheritance
    (Claim : NodeSnapshot → Prop)
    (Assumptions : NodeSnapshot → Prop)
    (EvidenceValid : Evidence → NodeSnapshot → Prop)
    (Reason : Type)
    (G : DependencyGraph)
    (roots : List Obligation)
    {oldState newState : NodeSnapshot}
    (d : EvidenceDisposition Claim Assumptions EvidenceValid
      (graphInvalidates G roots) Reason oldState newState)
    (hSameNode : oldState.obligation = newState.obligation)
    (hRevisionChanged : oldState.revision ≠ newState.revision)
    {prerequisite : Obligation}
    (hPrerequisiteAffected : Affected G roots prerequisite)
    (hDependency : dependsOn G newState.obligation prerequisite) :
    ¬ isInherited Claim Assumptions EvidenceValid
      (graphInvalidates G roots) Reason d := by
  apply affected_node_blocks_inheritance Claim Assumptions EvidenceValid
    Reason G roots d hSameNode hRevisionChanged
  exact invalidation_propagates G roots hPrerequisiteAffected hDependency

/--
An unaffected node cannot be invalidated by a transition that changes only
its revision. This is necessary, but not sufficient, for inheritance; the
StateLifecycle preservation witness remains mandatory.
-/
theorem unaffected_node_no_graph_invalidation
    (G : DependencyGraph)
    (roots : List Obligation)
    {oldState newState : NodeSnapshot}
    (hSameNode : oldState.obligation = newState.obligation)
    (hUnaffected : ¬ Affected G roots oldState.obligation) :
    ¬ graphInvalidates G roots oldState newState := by
  intro hInvalid
  exact hUnaffected (by
    rcases hInvalid with ⟨_, _, hAffected⟩
    simpa [hSameNode] using hAffected)

end GATTS.Abstention
