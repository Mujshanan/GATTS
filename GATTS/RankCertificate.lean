import GATTS.Benchmark
import GATTS.WellFoundedRecovery

namespace GATTS.CMI

/--
A rank certificate packages a proposed topological ranking with a Lean proof
that every dependency edge strictly decreases rank. The producer may be
external; acceptance depends on the kernel-checkable proof field.
-/
structure RankCertificate (G : DependencyGraph) where
  rank : Obligation → Nat
  decreases : RankedDependencyOrder G rank

/-- The certificate's ranking is sufficient for global selective recovery. -/
theorem rank_certificate_selective_recovery_sound
    {G : DependencyGraph}
    (order : RankCertificate G)
    (accepted : List Obligation)
    (hClosed : DependencyClosed G accepted)
    (Target : Obligation → Prop)
    (certificate :
      ∀ o, o ∈ accepted → ProofCarryingObligation Target G o) :
    ∀ o, o ∈ accepted → Target o :=
  well_founded_selective_recovery_sound
    G order.rank order.decreases accepted hClosed Target certificate

/-- A ranking for the current provisional benchmark graph. -/
def benchmarkRank (o : Obligation) : Nat :=
  match o with
  | .finalCMIEndpoint => 1
  | _ => 0

/--
The current benchmark graph has two edges from the endpoint to its
manuscript-level prerequisites. Both prerequisites receive lower rank.
-/
def benchmarkRankCertificate : RankCertificate benchmarkGraph where
  rank := benchmarkRank
  decreases := by
    intro dependent prerequisite hEdge
    simp [dependsOn, benchmarkGraph] at hEdge
    rcases hEdge with hEdge | hEdge
    · rcases hEdge with ⟨rfl, rfl⟩
      simp [benchmarkRank]
    · rcases hEdge with ⟨rfl, rfl⟩
      simp [benchmarkRank]

/-- A directed two-node cycle cannot admit a strictly decreasing Nat rank. -/
def twoNodeCycle : DependencyGraph :=
  [(.finalCMIEndpoint, .officialStatement),
   (.officialStatement, .finalCMIEndpoint)]

theorem no_rank_for_two_node_cycle :
    ¬ ∃ rank : Obligation → Nat, RankedDependencyOrder twoNodeCycle rank := by
  intro h
  rcases h with ⟨rank, hRank⟩
  have h₁ :
      rank .officialStatement < rank .finalCMIEndpoint :=
    hRank .finalCMIEndpoint .officialStatement
      (by simp [dependsOn, twoNodeCycle])
  have h₂ :
      rank .finalCMIEndpoint < rank .officialStatement :=
    hRank .officialStatement .finalCMIEndpoint
      (by simp [dependsOn, twoNodeCycle])
  omega

end GATTS.CMI
