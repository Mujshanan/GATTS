import GATTS.WellFoundedRecovery
import GATTS.RankChecker
import GATTS.TopologicalProducer

/-!
Machine-readable CI trust-cone snapshot.
Review this output when theorem dependencies or toolchains change.
-/
#print axioms GATTS.CMI.proof_carrying_obligation_sound
#print axioms GATTS.CMI.well_founded_selective_recovery_sound
#print axioms GATTS.CMI.rank_certificate_selective_recovery_sound
#print axioms GATTS.CMI.checked_rank_selective_recovery_sound
#print axioms GATTS.CMI.benchmark_topological_certificate_exists
#print axioms GATTS.CMI.two_node_cycle_topological_certificate_absent
