import Std

namespace GATTS.PRA.NegativeFixtures

/-- Intentionally invalid fixture: the verifier must detect sorryAx. -/
theorem injectedSorry : False := by
  sorry

#print axioms injectedSorry

end GATTS.PRA.NegativeFixtures
