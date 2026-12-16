import GATTS.RankCertificate

namespace GATTS.CMI

/--
Executable edge checker for a proposed ranking. Since Obligation is a finite
inductive type and the dependency graph is a finite list, this check examines
every edge in the supplied graph.
-/
def checkRankCertificate
    (G : DependencyGraph) (rank : Obligation → Nat) : Bool :=
  G.all fun edge => decide (rank edge.2 < rank edge.1)

/--
A successful executable check implies the proposition required by the
well-founded recovery theorem. The graph is checked edge-by-edge; no
unexamined edge can be used by the theorem.
-/
theorem checked_rank_is_ranked
    (G : DependencyGraph) (rank : Obligation → Nat)
    (hcheck : checkRankCertificate G rank = true) :
    RankedDependencyOrder G rank := by
  intro dependent prerequisite hEdge
  have hall :
      ∀ edge ∈ G, decide (rank edge.2 < rank edge.1) = true := by
    intro edge hEdge
    exact (List.all_eq_true).mp hcheck edge hEdge
  have hbool :
      decide (rank prerequisite < rank dependent) = true :=
    hall (dependent, prerequisite) hEdge
  exact of_decide_eq_true hbool

/-- A checked certificate can be used without a manually supplied proof
of the edge-decrease proposition. -/
theorem checked_rank_selective_recovery_sound
    (G : DependencyGraph)
    (rank : Obligation → Nat)
    (hcheck : checkRankCertificate G rank = true)
    (accepted : List Obligation)
    (hClosed : DependencyClosed G accepted)
    (Target : Obligation → Prop)
    (certificate :
      ∀ o, o ∈ accepted → ProofCarryingObligation Target G o) :
    ∀ o, o ∈ accepted → Target o :=
  well_founded_selective_recovery_sound
    G rank (checked_rank_is_ranked G rank hcheck)
    accepted hClosed Target certificate

/-- The checker accepts the benchmark ranking. -/
theorem benchmark_rank_check_passes :
    checkRankCertificate benchmarkGraph benchmarkRank = true := by
  decide

/-- The checker rejects the concrete two-node cyclic graph for every rank. -/
theorem cycle_rank_check_fails (rank : Obligation → Nat) :
    checkRankCertificate twoNodeCycle rank = false := by
  cases h : checkRankCertificate twoNodeCycle rank with
  | false => rfl
  | true =>
      have hranked := checked_rank_is_ranked twoNodeCycle rank h
      exact False.elim (no_rank_for_two_node_cycle ⟨rank, hranked⟩)

end GATTS.CMI
