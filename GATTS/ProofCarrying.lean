import GATTS.Obligations

namespace GATTS.CMI

/--
Stable source coordinates attached to a proof or derivation.
These strings are identifiers only: this Lean structure does not itself
authenticate a digest or prove that a remote source is immutable.
--/
structure SourceBinding where
  sourceId : String
  revision : String
  contentDigest : String
  locator : String
  deriving Repr, DecidableEq

/--
A proof-carrying obligation binds one formal proposition to its intended
target and derives that formal proposition from an exact list of prerequisites.
The graph neighborhood must coincide with that list.
--/
structure ProofCarryingObligation
    (Target : Obligation → Prop)
    (G : DependencyGraph) (o : Obligation) where
  FormalStatement : Prop
  prerequisites : List Obligation
  edge_of_prerequisite :
    ∀ prerequisite, prerequisite ∈ prerequisites →
      dependsOn G o prerequisite
  prerequisite_of_edge :
    ∀ prerequisite, dependsOn G o prerequisite →
      prerequisite ∈ prerequisites
  deriveFormalStatement :
    (∀ prerequisite, prerequisite ∈ prerequisites →
      Target prerequisite) → FormalStatement
  correspondence : FormalStatement ↔ Target o
  formalSource : SourceBinding
  dependencySource : SourceBinding

/--
Local proof-carrying soundness: prerequisite targets yield the formal
statement, and the explicit correspondence witness yields the intended target.
--/
theorem proof_carrying_obligation_sound
    {Target : Obligation → Prop} {G : DependencyGraph}
    {o : Obligation}
    (c : ProofCarryingObligation Target G o)
    (hPrerequisites :
      ∀ prerequisite, prerequisite ∈ c.prerequisites →
        Target prerequisite) :
    Target o := by
  exact c.correspondence.mp (c.deriveFormalStatement hPrerequisites)

/-- Every declared prerequisite is an actual graph edge. -/
theorem proof_carrying_edges_are_recorded
    {Target : Obligation → Prop} {G : DependencyGraph}
    {o prerequisite : Obligation}
    (c : ProofCarryingObligation Target G o)
    (h : prerequisite ∈ c.prerequisites) :
    dependsOn G o prerequisite :=
  c.edge_of_prerequisite prerequisite h

/-- Every graph edge into a proof-carrying node is declared by its witness. -/
theorem graph_edges_are_not_omitted
    {Target : Obligation → Prop} {G : DependencyGraph}
    {o prerequisite : Obligation}
    (c : ProofCarryingObligation Target G o)
    (h : dependsOn G o prerequisite) :
    prerequisite ∈ c.prerequisites :=
  c.prerequisite_of_edge prerequisite h

/-- A correspondence witness alone proves the target only when its
formal statement is itself established; provenance is recorded separately. -/
structure CorrespondenceWitness
    (Target : Obligation → Prop) (o : Obligation) where
  FormalStatement : Prop
  formalProof : FormalStatement
  correspondence : FormalStatement ↔ Target o
  source : SourceBinding

theorem correspondence_witness_proves_target
    {Target : Obligation → Prop} {o : Obligation}
    (w : CorrespondenceWitness Target o) : Target o :=
  w.correspondence.mp w.formalProof

end GATTS.CMI
