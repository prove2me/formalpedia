-- Prove2me | Definitions.hex_f7.hex_d5.Def_MetricVoting_Baselines_KempeDisplayClaims
-- name    : MetricVoting_Baselines_KempeDisplayClaims
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T07:09:29.903153+00:00
-- url     : https://prove2.me/theorems/f7d5539a-365d-5e7a-a0d6-40ecd5acb638
-- title:
--   Displayed estimates in the squared-plurality sensitivity proof
-- statement:
--   This file exposes the intermediate quantities and estimates appearing in the
--   manuscript's proof of the Kempe-rule sensitivity bound.  The main guarantee
--   module proves the final aggregate estimate; here the two summands and every
--   step of the displayed `A₁` chain are stated separately.

import Definitions.hex_b2.hex_f0.Def_MetricVoting_Baselines_KempeGuarantees

/-!
# Displayed estimates in the squared-plurality sensitivity proof

This file exposes the intermediate quantities and estimates appearing in the
manuscript's proof of the Kempe-rule sensitivity bound.  The main guarantee
module proves the final aggregate estimate; here the two summands and every
step of the displayed `A₁` chain are stated separately.
-/

set_option autoImplicit false

namespace MetricVoting.Kempe

open scoped BigOperators ENNReal Classical NNReal

noncomputable section

universe u v

/-- The first term `A₁` in the manuscript's squared-plurality deletion split. -/
def squaredDeletionAOne
    {V : Type u} {C : Type v} {sigma : Profile V C}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric sigma) (o : C) : ℝ :=
  (∑ voter : V, (deletionWeight sigma voter : ℝ) *
      d.candidateDistance (RandomDictatorship.topChoice sigma voter) o) /
    (Fintype.card V : ℝ)

/-- The second term `A₂` in the manuscript's squared-plurality deletion split. -/
def squaredDeletionATwo
    {V : Type u} {C : Type v} {sigma : Profile V C}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric sigma) (o : C)
    (hV : 2 ≤ Fintype.card V) : ℝ :=
  (∑ voter : V, (deletionWeight sigma voter : ℝ) *
      Lottery.expectation (squaredDeletionOutcome sigma voter hV)
        (fun c ↦ d.candidateDistance c o)) /
    (Fintype.card V : ℝ)

/-- P093: averaging the fixed-voter transport estimate gives the manuscript's
`A₁ + A₂` split. -/
theorem squaredAverageDeletion_le_AOne_add_ATwo
    {V : Type u} {C : Type v} {sigma : Profile V C}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric sigma) (o : C)
    (hV : 2 ≤ Fintype.card V) :
    (∑ voter : V,
        Transport.candidateEMD d (squaredPlurality sigma)
          (squaredDeletionOutcome sigma voter hV)) /
        (Fintype.card V : ℝ) ≤
      squaredDeletionAOne d o + squaredDeletionATwo d o hV := by
  have hn : (0 : ℝ) < Fintype.card V := by
    exact_mod_cast Fintype.card_pos
  have hpoint (voter : V) :
      Transport.candidateEMD d (squaredPlurality sigma)
          (squaredDeletionOutcome sigma voter hV) ≤
        (deletionWeight sigma voter : ℝ) *
          d.candidateDistance (RandomDictatorship.topChoice sigma voter) o +
        (deletionWeight sigma voter : ℝ) *
          Lottery.expectation (squaredDeletionOutcome sigma voter hV)
            (fun c ↦ d.candidateDistance c o) := by
    letI : Nonempty {u : V // u ≠ voter} :=
      SensitivityBoundary.remainingVotersNonempty voter hV
    change Transport.candidateEMD d (squaredPlurality sigma)
        (squaredPlurality (sigma.delete voter)) ≤ _
    calc
      Transport.candidateEMD d (squaredPlurality sigma)
          (squaredPlurality (sigma.delete voter)) ≤
        (deletionWeight sigma voter : ℝ) *
          Lottery.expectation (squaredPlurality (sigma.delete voter))
            (fun c ↦ d.candidateDistance
              (RandomDictatorship.topChoice sigma voter) c) :=
        squaredPlurality_deletion_emd_le d voter hV
      _ ≤ (deletionWeight sigma voter : ℝ) *
          (d.candidateDistance (RandomDictatorship.topChoice sigma voter) o +
            Lottery.expectation (squaredPlurality (sigma.delete voter))
              (fun c ↦ d.candidateDistance c o)) := by
        exact mul_le_mul_of_nonneg_left
          (expectation_distance_triangle d _ _ o) (by positivity)
      _ = (deletionWeight sigma voter : ℝ) *
            d.candidateDistance (RandomDictatorship.topChoice sigma voter) o +
          (deletionWeight sigma voter : ℝ) *
            Lottery.expectation (squaredPlurality (sigma.delete voter))
              (fun c ↦ d.candidateDistance c o) := by ring
  have hsum := Finset.sum_le_sum
    (fun voter (_ : voter ∈ (Finset.univ : Finset V)) ↦ hpoint voter)
  calc
    (∑ voter : V,
        Transport.candidateEMD d (squaredPlurality sigma)
          (squaredDeletionOutcome sigma voter hV)) /
        (Fintype.card V : ℝ) ≤
      (∑ voter : V,
        ((deletionWeight sigma voter : ℝ) *
            d.candidateDistance (RandomDictatorship.topChoice sigma voter) o +
          (deletionWeight sigma voter : ℝ) *
            Lottery.expectation (squaredDeletionOutcome sigma voter hV)
              (fun c ↦ d.candidateDistance c o))) /
        (Fintype.card V : ℝ) :=
      (div_le_div_iff_of_pos_right hn).2 hsum
    _ = squaredDeletionAOne d o + squaredDeletionATwo d o hV := by
      unfold squaredDeletionAOne squaredDeletionATwo
      rw [Finset.sum_add_distrib]
      ring

/-- The count-square expression in the first line of the manuscript's `A₁`
chain. -/
def squaredDeletionAOneCountBound
    {V : Type u} {C : Type v} {sigma : Profile V C}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric sigma) (o : C) : ℝ :=
  (2 / ((Fintype.card V : ℝ) * (squareTotal sigma : ℝ))) *
    ∑ c : C, (topCount sigma c : ℝ) ^ 2 * d.candidateDistance c o

/-- P095, first line: `r_{t_i} ≤ 2 N_{t_i}` and double counting bound `A₁`. -/
theorem squaredDeletionAOne_le_countBound
    {V : Type u} {C : Type v} {sigma : Profile V C}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric sigma) (o : C) :
    squaredDeletionAOne d o ≤ squaredDeletionAOneCountBound d o := by
  have hn : (0 : ℝ) < Fintype.card V := by
    exact_mod_cast Fintype.card_pos
  have hS : (0 : ℝ) < squareTotal sigma := by
    exact_mod_cast squareTotal_pos sigma
  have hpoint (voter : V) :
      (deletionWeight sigma voter : ℝ) *
          d.candidateDistance (RandomDictatorship.topChoice sigma voter) o ≤
        ((2 * (topCount sigma
          (RandomDictatorship.topChoice sigma voter) : ℝ)) /
            (squareTotal sigma : ℝ)) *
          d.candidateDistance (RandomDictatorship.topChoice sigma voter) o := by
    rw [deletionWeight_real]
    apply mul_le_mul_of_nonneg_right _
      (d.candidateDistance_nonneg _ _)
    apply (div_le_div_iff_of_pos_right hS).2
    have hr : deletionMass sigma voter ≤
        2 * topCount sigma (RandomDictatorship.topChoice sigma voter) := by
      unfold deletionMass
      exact Nat.sub_le _ _
    exact_mod_cast hr
  have hsum :
      ∑ voter : V,
          (deletionWeight sigma voter : ℝ) *
            d.candidateDistance (RandomDictatorship.topChoice sigma voter) o ≤
        (2 / (squareTotal sigma : ℝ)) *
          ∑ c : C, (topCount sigma c : ℝ) ^ 2 *
            d.candidateDistance c o := by
    calc
      ∑ voter : V,
          (deletionWeight sigma voter : ℝ) *
            d.candidateDistance (RandomDictatorship.topChoice sigma voter) o ≤
        ∑ voter : V,
          ((2 * (topCount sigma
            (RandomDictatorship.topChoice sigma voter) : ℝ)) /
              (squareTotal sigma : ℝ)) *
            d.candidateDistance (RandomDictatorship.topChoice sigma voter) o :=
          Finset.sum_le_sum fun voter _ ↦ hpoint voter
      _ = (2 / (squareTotal sigma : ℝ)) *
          ∑ voter : V,
            (topCount sigma
              (RandomDictatorship.topChoice sigma voter) : ℝ) *
              d.candidateDistance (RandomDictatorship.topChoice sigma voter) o := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro voter _
        ring
      _ = (2 / (squareTotal sigma : ℝ)) *
          ∑ c : C, (topCount sigma c : ℝ) ^ 2 *
            d.candidateDistance c o := by
        apply congrArg ((2 / (squareTotal sigma : ℝ)) * ·)
        rw [← sum_topCount_mul sigma
          (fun c ↦ (topCount sigma c : ℝ) * d.candidateDistance c o)]
        apply Finset.sum_congr rfl
        intro c _
        ring
  unfold squaredDeletionAOne squaredDeletionAOneCountBound
  calc
    (∑ voter : V, (deletionWeight sigma voter : ℝ) *
        d.candidateDistance (RandomDictatorship.topChoice sigma voter) o) /
        (Fintype.card V : ℝ) ≤
      ((2 / (squareTotal sigma : ℝ)) *
        ∑ c : C, (topCount sigma c : ℝ) ^ 2 *
          d.candidateDistance c o) /
        (Fintype.card V : ℝ) :=
      (div_le_div_iff_of_pos_right hn).2 hsum
    _ = (2 / ((Fintype.card V : ℝ) * (squareTotal sigma : ℝ))) *
        ∑ c : C, (topCount sigma c : ℝ) ^ 2 *
          d.candidateDistance c o := by ring

/-- P095, second line: the count-square expression is the squared-plurality
expectation. -/
theorem squaredDeletionAOneCountBound_eq_expectation
    {V : Type u} {C : Type v} {sigma : Profile V C}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric sigma) (o : C) :
    squaredDeletionAOneCountBound d o =
      (2 / (Fintype.card V : ℝ)) *
        Lottery.expectation (squaredPlurality sigma)
          (fun c ↦ d.candidateDistance c o) := by
  have hExpectation :
      Lottery.expectation (squaredPlurality sigma)
          (fun c ↦ d.candidateDistance c o) =
        (1 / (squareTotal sigma : ℝ)) *
          ∑ c : C, (topCount sigma c : ℝ) ^ 2 *
            d.candidateDistance c o := by
    unfold Lottery.expectation
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c _
    rw [realMass_squaredPlurality]
    ring
  unfold squaredDeletionAOneCountBound
  rw [hExpectation]
  ring

/-- P095, third line: squared plurality is controlled by the uniform
first-choice expectation. -/
theorem squaredExpectationTerm_le_uniformTopTerm
    {V : Type u} {C : Type v} {sigma : Profile V C}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric sigma) (o : C) :
    (2 / (Fintype.card V : ℝ)) *
        Lottery.expectation (squaredPlurality sigma)
          (fun c ↦ d.candidateDistance c o) ≤
      (2 * (Fintype.card C : ℝ) / (Fintype.card V : ℝ)) *
        finiteAverage (fun voter : V ↦
          d.candidateDistance (RandomDictatorship.topChoice sigma voter) o) := by
  have hn : (0 : ℝ) < Fintype.card V := by
    exact_mod_cast Fintype.card_pos
  have hExpectation := squaredPlurality_expectation_le sigma
    (fun c ↦ d.candidateDistance c o)
    (fun c ↦ d.candidateDistance_nonneg c o)
  calc
    (2 / (Fintype.card V : ℝ)) *
        Lottery.expectation (squaredPlurality sigma)
          (fun c ↦ d.candidateDistance c o) ≤
      (2 / (Fintype.card V : ℝ)) *
        (((Fintype.card C : ℝ) / (Fintype.card V : ℝ)) *
          ∑ voter : V,
            d.candidateDistance
              (RandomDictatorship.topChoice sigma voter) o) :=
      mul_le_mul_of_nonneg_left hExpectation (by positivity)
    _ = (2 * (Fintype.card C : ℝ) / (Fintype.card V : ℝ)) *
        finiteAverage (fun voter : V ↦
          d.candidateDistance
            (RandomDictatorship.topChoice sigma voter) o) := by
      unfold finiteAverage
      ring

/-- P095, fourth line: every first choice is at most twice as far from the
optimum as its voter. -/
theorem uniformTopTerm_le_four_cardRatio_optimum
    {V : Type u} {C : Type v} {sigma : Profile V C}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric sigma) (o : C)
    (ho : candidateSocialCost d o = optimalSocialCost d) :
    (2 * (Fintype.card C : ℝ) / (Fintype.card V : ℝ)) *
        finiteAverage (fun voter : V ↦
          d.candidateDistance (RandomDictatorship.topChoice sigma voter) o) ≤
      (4 * (Fintype.card C : ℝ) / (Fintype.card V : ℝ)) *
        optimalSocialCost d := by
  have hn : (0 : ℝ) < Fintype.card V := by
    exact_mod_cast Fintype.card_pos
  have hAverage :
      finiteAverage (fun voter : V ↦
          d.candidateDistance (RandomDictatorship.topChoice sigma voter) o) ≤
        2 * optimalSocialCost d := by
    calc
      finiteAverage (fun voter : V ↦
          d.candidateDistance
            (RandomDictatorship.topChoice sigma voter) o) ≤
        finiteAverage (fun voter : V ↦
          2 * d.voterCandidateDistance voter o) := by
        unfold finiteAverage
        apply (div_le_div_iff_of_pos_right hn).2
        exact Finset.sum_le_sum fun voter _ ↦
          RandomDictatorship.candidateTop_distance_le_two d voter o
      _ = 2 * candidateSocialCost d o := by
        unfold finiteAverage candidateSocialCost
        rw [← Finset.mul_sum]
        ring
      _ = 2 * optimalSocialCost d := by rw [ho]
  calc
    (2 * (Fintype.card C : ℝ) / (Fintype.card V : ℝ)) *
        finiteAverage (fun voter : V ↦
          d.candidateDistance (RandomDictatorship.topChoice sigma voter) o) ≤
      (2 * (Fintype.card C : ℝ) / (Fintype.card V : ℝ)) *
        (2 * optimalSocialCost d) :=
      mul_le_mul_of_nonneg_left hAverage (by positivity)
    _ = (4 * (Fintype.card C : ℝ) / (Fintype.card V : ℝ)) *
        optimalSocialCost d := by ring

/-- P095 as one theorem: all four relations in the manuscript's displayed
`A₁` chain, in their displayed order. -/
theorem squaredDeletionAOne_fullChain
    {V : Type u} {C : Type v} {sigma : Profile V C}
    [Fintype V] [Nonempty V] [Fintype C] [Nonempty C]
    (d : ConsistentPseudoMetric sigma) (o : C)
    (ho : candidateSocialCost d o = optimalSocialCost d) :
    squaredDeletionAOne d o ≤ squaredDeletionAOneCountBound d o ∧
    squaredDeletionAOneCountBound d o =
      (2 / (Fintype.card V : ℝ)) *
        Lottery.expectation (squaredPlurality sigma)
          (fun c ↦ d.candidateDistance c o) ∧
    (2 / (Fintype.card V : ℝ)) *
        Lottery.expectation (squaredPlurality sigma)
          (fun c ↦ d.candidateDistance c o) ≤
      (2 * (Fintype.card C : ℝ) / (Fintype.card V : ℝ)) *
        finiteAverage (fun voter : V ↦
          d.candidateDistance (RandomDictatorship.topChoice sigma voter) o) ∧
    (2 * (Fintype.card C : ℝ) / (Fintype.card V : ℝ)) *
        finiteAverage (fun voter : V ↦
          d.candidateDistance (RandomDictatorship.topChoice sigma voter) o) ≤
      (4 * (Fintype.card C : ℝ) / (Fintype.card V : ℝ)) *
        optimalSocialCost d := by
  exact ⟨squaredDeletionAOne_le_countBound d o,
    squaredDeletionAOneCountBound_eq_expectation d o,
    squaredExpectationTerm_le_uniformTopTerm d o,
    uniformTopTerm_le_four_cardRatio_optimum d o ho⟩

end

end MetricVoting.Kempe


