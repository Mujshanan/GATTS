import GATTS.ProofCarrying

namespace GATTS.CMI

/--
A rank is a well-founded proof order when every prerequisite has strictly
smaller rank than the obligation that uses it. This rules out circular
justification in the accepted proof graph.
-/
def RankedDependencyOrder (G : DependencyGraph) (rank : Obligation → Nat) : Prop :=
  ∀ dependent prerequisite,
    dependsOn G dependent prerequisite →
    rank prerequisite < rank dependent

/--
Global soundness by induction on the dependency rank.

For every accepted obligation, its proof-carrying witness derives the formal
statement from all prerequisites. Dependency closure ensures those
prerequisites are also accepted. Strict rank decrease makes their targets
available by induction. The correspondence equivalence then yields the
intended target claim.

This proof uses only ordinary Nat induction, strengthening the induction
hypothesis to cover every rank at most the current bound. It is compatible
with the repository's pinned Lean 4.19.0 toolchain.
-/
theorem well_founded_selective_recovery_sound
    (G : DependencyGraph)
    (rank : Obligation → Nat)
    (hRank : RankedDependencyOrder G rank)
    (accepted : List Obligation)
    (hClosed : DependencyClosed G accepted)
    (Target : Obligation → Prop)
    (certificate :
      ∀ o, o ∈ accepted → ProofCarryingObligation Target G o) :
    ∀ o, o ∈ accepted → Target o := by
  have proveUpTo :
      ∀ n k, k ≤ n → ∀ o, rank o = k → o ∈ accepted → Target o := by
    intro n
    induction n with
    | zero =>
        intro k hk o hRankO hAccepted
        have hk0 : k = 0 := by omega
        have hRankO0 : rank o = 0 := by simpa [hk0] using hRankO
        let c := certificate o hAccepted
        apply proof_carrying_obligation_sound c
        intro prerequisite hPrerequisite
        have hEdge : dependsOn G o prerequisite :=
          c.edge_of_prerequisite prerequisite hPrerequisite
        have hSmaller : rank prerequisite < 0 := by
          rw [← hRankO0]
          exact hRank o prerequisite hEdge
        omega
    | succ n ih =>
        intro k hk o hRankO hAccepted
        let c := certificate o hAccepted
        apply proof_carrying_obligation_sound c
        intro prerequisite hPrerequisite
        have hEdge : dependsOn G o prerequisite :=
          c.edge_of_prerequisite prerequisite hPrerequisite
        have hPrerequisiteAccepted : prerequisite ∈ accepted :=
          hClosed o prerequisite hAccepted hEdge
        have hSmaller : rank prerequisite < k := by
          rw [← hRankO]
          exact hRank o prerequisite hEdge
        have hBelowBound : rank prerequisite ≤ n := by omega
        exact ih (rank prerequisite) hBelowBound prerequisite rfl
          hPrerequisiteAccepted
  intro o hAccepted
  exact proveUpTo (rank o) (rank o) (Nat.le_refl _) o rfl hAccepted

/--
The accepted graph must be dependency-closed. Otherwise a node could be
accepted while omitting a premise needed by its proof witness.
-/
theorem accepted_graph_cannot_omit_prerequisite
    (G : DependencyGraph) (accepted : List Obligation)
    (hClosed : DependencyClosed G accepted)
    {dependent prerequisite : Obligation}
    (hDependent : dependent ∈ accepted)
    (hEdge : dependsOn G dependent prerequisite) :
    prerequisite ∈ accepted :=
  hClosed dependent prerequisite hDependent hEdge

end GATTS.CMI
