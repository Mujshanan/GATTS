import GATTS.Obligations
import GATTS.Benchmark
import GATTS.Recovery
import GATTS.ProofCarrying
import GATTS.WellFoundedRecovery
import GATTS.RankCertificate
import GATTS.RankChecker
import GATTS.TopologicalProducer
import GATTS.ClaimSemantics
import GATTS.CMIApplication
import GATTS.Abstention.Certification
import GATTS.Abstention.StateLifecycle
import GATTS.Abstention.GraphLifecycle
import GATTS.Abstention.ConflictBoundary
import GATTS.Abstention.FiniteWellFounded
import GATTS.Abstention.RuntimeSafety
import GATTS.Abstention.StatisticalCoverage
import GATTS.Abstention.FiniteExchangeability
import GATTS.Abstention.PermutationExchangeability

open GATTS.CMI

def main : IO Unit := do
  IO.println "GATTS migrated foundation loaded."
  IO.println s!"m+5 mismatch with no replacement: {reprStr (decideDisposition false none)}"
  IO.println s!"verified replacement: {reprStr (decideDisposition false (some (true, true)))}"
  IO.println s!"pressure-flux replacement pending audit: {reprStr (decideDisposition false none)}"
  IO.println "AB-01 through AB-09a abstention, evidence lifecycle, and permutation-generated finite rank symmetry modules imported."
