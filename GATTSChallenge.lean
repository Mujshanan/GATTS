import GATTS.ProofCarrying

namespace GATTS.CMI

/-- Challenge-side definition of the well-founded ranking condition. -/
def RankedDependencyOrder (G : DependencyGraph) (rank : Obligation → Nat) : Prop :=
  ∀ dependent prerequisite,
    dependsOn G dependent prerequisite →
    rank prerequisite < rank dependent

/-- Separately maintained challenge statement for the finite well-founded recovery theorem.
The proposition is copied from the reviewed target declaration; only its proof
is intentionally omitted in this challenge module. -/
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
  sorry

end GATTS.CMI
