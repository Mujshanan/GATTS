import GATTS.Abstention.StatisticalCoverage

/-!
# GATTS AB-08 — finite exchangeable rank symmetry

This module replaces AB-07's supplied rank-count identity with a finite
combinatorial symmetry theorem.

A finite exchangeable rank space consists of a finite outcome type, a rank
map into Fin n, and explicit equivalences between every pair of rank fibres.
The equivalences are the formal symmetry witness: they express that changing
the distinguished rank does not change the number of outcomes.

The theorem below derives equal fibre cardinalities from those equivalences.
It does not assume a numerical rank-count identity.

Scope boundary:
* This models a finite, tie-free rank experiment.
* The fibre equivalences must be justified by the application's exchangeability
  construction; they are not inferred from observational data.
* This file proves uniformity of rank fibres, not yet a full conformal
  calibration theorem for arbitrary score functions or distribution shift.
-/

namespace GATTS.Abstention

/--
A finite exchangeable rank space.

rankFiberEquiv is a bijection between outcomes whose distinguished
rank is i and outcomes whose distinguished rank is j. This is the
finite symmetry condition corresponding to exchangeability.
-/
structure FiniteExchangeableRankSpace (n : Nat) where
  Outcome : Type
  outcomeFintype : Fintype Outcome
  outcomeDecidableEq : DecidableEq Outcome
  rank : Outcome → Fin n
  rankFiberEquiv :
    ∀ i j : Fin n,
      {ω : Outcome // rank ω = i} ≃ {ω : Outcome // rank ω = j}

namespace FiniteExchangeableRankSpace

variable {n : Nat} (M : FiniteExchangeableRankSpace n)

/-- Every two rank fibres have the same finite cardinality. -/
theorem rank_fiber_card_eq (i j : Fin n) :
    Fintype.card {ω : M.Outcome // M.rank ω = i} =
      Fintype.card {ω : M.Outcome // M.rank ω = j} := by
  exact Fintype.card_congr (M.rankFiberEquiv i j)

/-- The rank of the distinguished observation has equal fibre counts. -/
theorem rank_fibres_uniform :
    ∀ i j : Fin n,
      Fintype.card {ω : M.Outcome // M.rank ω = i} =
        Fintype.card {ω : M.Outcome // M.rank ω = j} := by
  intro i j
  exact M.rank_fiber_card_eq i j

end FiniteExchangeableRankSpace

/--
A proof-carrying finite rank-uniformity result.

The certificate records the rank space and the threshold. The derived
uniformity theorem is obtained from fibre symmetry rather than a caller-
supplied equation such as rankSuccesses = threshold + 1.
-/
structure FiniteRankUniformityCertificate (n : Nat) where
  space : FiniteExchangeableRankSpace n
  threshold : Fin n

theorem finite_exchangeability_implies_equal_rank_fibres
    {n : Nat} (certificate : FiniteRankUniformityCertificate n) :
    ∀ i j : Fin n,
      Fintype.card
          {ω : certificate.space.Outcome // certificate.space.rank ω = i} =
        Fintype.card
          {ω : certificate.space.Outcome // certificate.space.rank ω = j} := by
  intro i j
  exact certificate.space.rank_fiber_card_eq i j

/--
AB-08 currently proves the finite symmetry-to-uniformity step. It deliberately
does not identify this result with individual prediction correctness.
-/
theorem finite_rank_uniformity_is_population_level
    {n : Nat} (certificate : FiniteRankUniformityCertificate n) :
    ∀ i j : Fin n,
      Fintype.card
          {ω : certificate.space.Outcome // certificate.space.rank ω = i} =
        Fintype.card
          {ω : certificate.space.Outcome // certificate.space.rank ω = j} := by
  exact finite_exchangeability_implies_equal_rank_fibres certificate

end GATTS.Abstention
