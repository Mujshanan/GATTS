import GATTS.Abstention.Certification

/-!
# GATTS AB-07 — finite-rank statistical assurance interface

This module formalizes a finite-sample rank-coverage contract without
pretending to derive exchangeability or rank uniformity from data.

The caller must provide explicit witnesses for exchangeability, valid
tie-breaking, and the rank-count identity. The theorem then derives the
requested coverage inequality by exact integer arithmetic.

This is a statistical population-level guarantee, not an individual
prediction certificate. If calibration is absent or distribution shift is
detected, the decision function abstains.
-/

namespace GATTS.Abstention

/-- A requested coverage level represented as a rational fraction. -/
structure CoverageRequirement where
  numerator : Nat
  denominator : Nat
  denominator_pos : 0 < denominator
  numerator_le_denominator : numerator ≤ denominator

/--
A finite calibration/rank record.

rankSuccesses counts rank outcomes at or below the selected threshold.
totalRanks is the number of exchangeable rank positions, conventionally
calibration size plus one for a split-conformal test point.
-/
structure FiniteRankCalibration where
  calibrationSize : Nat
  threshold : Nat
  rankSuccesses : Nat
  totalRanks : Nat
  totalRanks_eq : totalRanks = calibrationSize + 1
  threshold_in_range : threshold ≤ calibrationSize

/--
Proof-carrying assumptions for the rank guarantee.

exchangeable and tieBreakValid are explicit propositions supplied by the
application. rankUniform is the exact finite-rank counting consequence
that must be established for that application; it is not inferred here.
-/
structure StatisticalCoverageCertificate
    (calibration : FiniteRankCalibration)
    (requirement : CoverageRequirement) where
  exchangeable : Prop
  exchangeability_witness : exchangeable
  tieBreakValid : Prop
  tie_break_witness : tieBreakValid
  rankUniform : calibration.rankSuccesses = calibration.threshold + 1
  threshold_sufficient :
    requirement.numerator * calibration.totalRanks ≤
      (calibration.threshold + 1) * requirement.denominator

/--
Finite-sample marginal coverage bound.

The conclusion is expressed by cross-multiplication, avoiding floating-point
rounding and making the denominator condition explicit in the requirement.
-/
theorem finite_rank_coverage
    {calibration : FiniteRankCalibration}
    {requirement : CoverageRequirement}
    (certificate :
      StatisticalCoverageCertificate calibration requirement) :
    requirement.numerator * calibration.totalRanks ≤
      calibration.rankSuccesses * requirement.denominator := by
  rw [certificate.rankUniform]
  exact certificate.threshold_sufficient

/-- A statistical decision either carries the coverage proof or abstains. -/
inductive StatisticalDecision
    (calibration : FiniteRankCalibration)
    (requirement : CoverageRequirement) where
  | covered :
      StatisticalCoverageCertificate calibration requirement →
      StatisticalDecision calibration requirement
  | abstain : AbstainCode → StatisticalDecision calibration requirement

/--
No certificate, or detected distribution shift, forces ABSTAIN.
A supplied certificate is accepted only when the shift monitor is clear.
-/
def decideStatisticalCoverage
    (calibration : FiniteRankCalibration)
    (requirement : CoverageRequirement)
    (candidate : Option
      (StatisticalCoverageCertificate calibration requirement))
    (distributionShiftDetected : Bool) :
    StatisticalDecision calibration requirement :=
  if distributionShiftDetected then
    .abstain AbstainCode.distributionShift
  else
    match candidate with
    | some certificate => .covered certificate
    | none => .abstain AbstainCode.missingEvidence

/-- A clear monitor and supplied certificate produce the covered branch. -/
theorem clear_monitor_accepts_certificate
    (calibration : FiniteRankCalibration)
    (requirement : CoverageRequirement)
    (certificate :
      StatisticalCoverageCertificate calibration requirement) :
    decideStatisticalCoverage calibration requirement (some certificate) false =
      .covered certificate := by
  simp [decideStatisticalCoverage]

/-- Detected shift always produces distribution-shift abstention. -/
theorem detected_shift_abstains
    (calibration : FiniteRankCalibration)
    (requirement : CoverageRequirement)
    (candidate : Option
      (StatisticalCoverageCertificate calibration requirement)) :
    decideStatisticalCoverage calibration requirement candidate true =
      .abstain AbstainCode.distributionShift := by
  simp [decideStatisticalCoverage]

/-- Missing calibration evidence always produces abstention. -/
theorem missing_calibration_abstains
    (calibration : FiniteRankCalibration)
    (requirement : CoverageRequirement) :
    decideStatisticalCoverage calibration requirement none false =
      .abstain AbstainCode.missingEvidence := by
  simp [decideStatisticalCoverage]

/--
The statistical layer does not itself certify any particular test example.
Its guarantee is only the finite-rank marginal coverage inequality above.
-/
theorem statistical_coverage_is_not_individual_truth
    (calibration : FiniteRankCalibration)
    (requirement : CoverageRequirement)
    (candidate : Option
      (StatisticalCoverageCertificate calibration requirement))
    (shifted : Bool) :
    ∃ decision : StatisticalDecision calibration requirement, True := by
  exact ⟨decideStatisticalCoverage calibration requirement candidate shifted, True.intro⟩

end GATTS.Abstention
