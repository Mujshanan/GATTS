import GATTS.Abstention.FiniteExchangeability

/-!
# GATTS AB-09a — permutation-generated rank-fibre symmetry

This module makes the rank experiment's outcomes explicit permutations of a
finite index set. The distinguished rank is the image of index zero.
Swapping two target labels is intended to give a bijection between the
corresponding rank fibres.

This is a finite combinatorial symmetry lemma. It does not establish that a
real calibration sample is exchangeable, that scores are tie-free, or that
a conformal prediction set has a particular coverage level. Those remain
application-level obligations.
-/

namespace GATTS.Abstention

abbrev PermutationOutcome (n : Nat) := Equiv.Perm (Fin n)

def permutationRank {n : Nat} (ω : PermutationOutcome n) : Fin n := ω 0

def swapRankOutcome {n : Nat} (i j : Fin n)
    (ω : PermutationOutcome n) : PermutationOutcome n :=
  ω.trans (Equiv.swap i j)

theorem swapRankOutcome_involutive {n : Nat} (i j : Fin n) :
    Function.Involutive (swapRankOutcome i j) := by
  intro ω
  simp [swapRankOutcome]

def permutationRankFiberEquiv {n : Nat} (i j : Fin n) :
    {ω : PermutationOutcome n // permutationRank ω = i} ≃
      {ω : PermutationOutcome n // permutationRank ω = j} where
  toFun ω :=
    ⟨swapRankOutcome i j ω.1, by
      simp [swapRankOutcome, permutationRank, ω.2]⟩
  invFun ω :=
    ⟨swapRankOutcome i j ω.1, by
      simp [swapRankOutcome, permutationRank, ω.2]⟩
  left_inv := by
    intro ω
    apply Subtype.ext
    exact swapRankOutcome_involutive i j ω.1
  right_inv := by
    intro ω
    apply Subtype.ext
    exact swapRankOutcome_involutive i j ω.1

theorem permutation_rank_fiber_card_eq {n : Nat} (i j : Fin n) :
    Fintype.card
        {ω : PermutationOutcome n // permutationRank ω = i} =
      Fintype.card
        {ω : PermutationOutcome n // permutationRank ω = j} := by
  exact Fintype.card_congr (permutationRankFiberEquiv i j)

def permutationRankSpace (n : Nat) :
    FiniteExchangeableRankSpace n where
  Outcome := PermutationOutcome n
  outcomeFintype := inferInstance
  outcomeDecidableEq := inferInstance
  rank := permutationRank
  rankFiberEquiv := permutationRankFiberEquiv

theorem permutation_rank_fibres_uniform {n : Nat} :
    ∀ i j : Fin n,
      Fintype.card
          {ω : (permutationRankSpace n).Outcome //
            (permutationRankSpace n).rank ω = i} =
        Fintype.card
          {ω : (permutationRankSpace n).Outcome //
            (permutationRankSpace n).rank ω = j} := by
  intro i j
  exact permutation_rank_fiber_card_eq i j

end GATTS.Abstention
