import GATTS.Obligations

namespace GATTS.CMI

/--
Provisional dependency graph for the benchmark. These edges encode the
hypothesis that the final endpoint relies on each manuscript-level estimate.
They must be checked against the exact proof source before being treated as
empirically established dependencies.
-/
def benchmarkGraph : DependencyGraph :=
  [ (.finalCMIEndpoint, .inverseEstimatePaper_m4)
  , (.finalCMIEndpoint, .pressureFluxPaper)
  ]

theorem inverse_estimate_invalidation_reaches_endpoint :
    Affected benchmarkGraph [.inverseEstimatePaper_m4] .finalCMIEndpoint := by
  exact Affected.dependent
    (o := Obligation.finalCMIEndpoint)
    (prerequisite := Obligation.inverseEstimatePaper_m4)
    (Affected.root (by simp))
    (by
      change (Obligation.finalCMIEndpoint, Obligation.inverseEstimatePaper_m4) ∈ benchmarkGraph
      simp [benchmarkGraph])

theorem pressure_flux_invalidation_reaches_endpoint :
    Affected benchmarkGraph [.pressureFluxPaper] .finalCMIEndpoint := by
  exact Affected.dependent
    (o := Obligation.finalCMIEndpoint)
    (prerequisite := Obligation.pressureFluxPaper)
    (Affected.root (by simp))
    (by
      change (Obligation.finalCMIEndpoint, Obligation.pressureFluxPaper) ∈ benchmarkGraph
      simp [benchmarkGraph])

/-- The m+5 theorem cannot be silently substituted for the m+4 target. -/
example : decideDisposition false none = Disposition.abstain := by
  rfl

/-- A verified replacement with a matching target permits re-certification. -/
example :
    decideDisposition false (some (true, true)) =
      Disposition.recertified := by
  rfl

/-- A replacement with a failed target-correspondence check is withdrawn. -/
example :
    decideDisposition false (some (true, false)) =
      Disposition.withdrawn := by
  rfl

end GATTS.CMI
