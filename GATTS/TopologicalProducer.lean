import GATTS.RankChecker

namespace GATTS.CMI

/-- The finite obligation universe used by this benchmark. -/
def allObligations : List Obligation :=
  [ .officialStatement
  , .inverseEstimatePaper_m4
  , .inverseEstimateLean_m5
  , .pressureFluxPaper
  , .pressureFluxUpstreamLean
  , .pressureFluxCompanionLean
  , .finalCMIEndpoint
  ]

/--
Kahn-style topological ranking producer.

At each round it removes all remaining nodes whose prerequisites have
already been assigned a rank. A node is assigned one rank above all nodes
assigned in earlier rounds. If no node is ready while nodes remain, the
producer reports a cycle or a graph edge outside the supplied universe.
-/
def topologicalRankAux :
    Nat → List Obligation → DependencyGraph →
      List (Obligation × Nat) → Option (List (Obligation × Nat))
  | 0, remaining, _, assigned =>
      if remaining.isEmpty then some assigned else none
  | fuel + 1, remaining, graph, assigned =>
      if remaining.isEmpty then
        some assigned
      else
        let ready := remaining.filter fun node =>
          graph.all fun edge =>
            if decide (edge.1 = node) then
              assigned.any fun item => decide (item.1 = edge.2)
            else
              true
        if ready.isEmpty then
          none
        else
          let nextRank :=
            assigned.foldl (fun current item => max current item.2) 0 + 1
          let remaining' := remaining.filter fun node =>
            !(ready.any fun candidate => decide (candidate = node))
          let assigned' :=
            assigned ++ ready.map fun node => (node, nextRank)
          topologicalRankAux fuel remaining' graph assigned'

/-- Produce a ranking over the declared finite obligation universe. -/
def topologicalRank (G : DependencyGraph) :
    Option (List (Obligation × Nat)) :=
  topologicalRankAux (allObligations.length + 1) allObligations G []

/-- Interpret a produced finite ranking as a total rank function.
Missing nodes receive rank zero; the edge checker rejects any invalid
result before it can be turned into a certificate. -/
def rankFromList
    (ranks : List (Obligation × Nat)) (o : Obligation) : Nat :=
  ((ranks.find? fun item => decide (item.1 = o)).map
    (fun item => item.2)).getD 0

/--
Turn the producer's output into a proof-carrying RankCertificate only after
the executable checker accepts every graph edge.
-/
def produceRankCertificate (G : DependencyGraph) :
    Option (RankCertificate G) :=
  match topologicalRank G with
  | none => none
  | some ranks =>
      let rank := rankFromList ranks
      if h : checkRankCertificate G rank then
        some ⟨rank, checked_rank_is_ranked G rank h⟩
      else
        none

/-- The finite producer constructs and checks a certificate for the DAG
benchmark graph. -/
theorem benchmark_topological_certificate_exists :
    (produceRankCertificate benchmarkGraph).isSome = true := by
  decide

/-- The producer refuses the concrete cyclic graph. -/
theorem two_node_cycle_topological_certificate_absent :
    produceRankCertificate twoNodeCycle = none := by
  simp [produceRankCertificate, topologicalRank, topologicalRankAux,
    allObligations, twoNodeCycle]

end GATTS.CMI
