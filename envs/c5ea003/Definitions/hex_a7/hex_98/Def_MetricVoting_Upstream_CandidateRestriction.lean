-- Prove2me | Definitions.hex_a7.hex_98.Def_MetricVoting_Upstream_CandidateRestriction
-- name    : MetricVoting_Upstream_CandidateRestriction
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T06:28:45.729515+00:00
-- url     : https://prove2.me/theorems/a798fbd0-a15e-501c-bc6f-86e19ec053f6
-- title:
--   Restricting an election to a finite candidate set
-- statement:
--   Quasi-kernel pruning retains a literal candidate subtype.  This file relates
--   the induced profile, metric, and uniform lists to their ambient counterparts.

import Definitions.hex_c4.hex_01.Def_MetricVoting_Baselines_RandomDictatorship
import Definitions.hex_a4.hex_1c.Def_MetricVoting_Upstream_ThresholdPruning

/-!
# Restricting an election to a finite candidate set

Quasi-kernel pruning retains a literal candidate subtype.  This file relates
the induced profile, metric, and uniform lists to their ambient counterparts.
-/

set_option autoImplicit false

namespace MetricVoting.Upstream

open scoped BigOperators ENNReal

noncomputable section

universe u v

/-- The preference profile induced on a finite candidate subset. -/
@[reducible] def restrictProfile {V : Type u} {C : Type v}
    (sigma : Profile V C) (S : Finset C) : Profile V {c : C // c ∈ S} :=
  fun voter ↦ by
    letI : LinearOrder C := sigma voter
    exact inferInstance

@[simp]
theorem ranksAbove_restrictProfile_iff
    {V : Type u} {C : Type v} (sigma : Profile V C) (S : Finset C)
    (voter : V) (a b : {c : C // c ∈ S}) :
    Profile.RanksAbove (restrictProfile sigma S) voter a b ↔
      Profile.RanksAbove sigma voter a.1 b.1 := by
  rfl

/-- Embed voters and retained candidates in the ambient election. -/
def restrictSumEmbedding {V : Type u} {C : Type v} (S : Finset C) :
    V ⊕ {c : C // c ∈ S} → V ⊕ C
  | Sum.inl voter => Sum.inl voter
  | Sum.inr candidate => Sum.inr candidate.1

/-- Pull an ambient consistent pseudometric back to the retained candidate
subtype. -/
def restrictMetric {V : Type u} {C : Type v} {sigma : Profile V C}
    (S : Finset C) (d : ConsistentPseudoMetric sigma) :
    ConsistentPseudoMetric (restrictProfile sigma S) where
  space := PseudoMetricSpace.induced (restrictSumEmbedding S) d.space
  consistent := by
    intro voter a b hab
    exact d.consistent voter a.1 b.1 hab

@[simp]
theorem restrictMetric_voterCandidateDistance
    {V : Type u} {C : Type v} {sigma : Profile V C}
    (S : Finset C) (d : ConsistentPseudoMetric sigma)
    (voter : V) (candidate : {c : C // c ∈ S}) :
    (restrictMetric S d).voterCandidateDistance voter candidate =
      d.voterCandidateDistance voter candidate.1 := by
  rfl

@[simp]
theorem restrictMetric_candidateDistance
    {V : Type u} {C : Type v} {sigma : Profile V C}
    (S : Finset C) (d : ConsistentPseudoMetric sigma)
    (a b : {c : C // c ∈ S}) :
    (restrictMetric S d).candidateDistance a b =
      d.candidateDistance a.1 b.1 := by
  rfl

@[simp]
theorem restrictMetric_candidateSocialCost
    {V : Type u} {C : Type v} {sigma : Profile V C}
    [Fintype V] [Nonempty V]
    (S : Finset C) (d : ConsistentPseudoMetric sigma)
    (candidate : {c : C // c ∈ S}) :
    candidateSocialCost (restrictMetric S d) candidate =
      candidateSocialCost d candidate.1 := by
  unfold candidateSocialCost
  simp

/-- Forget the subtype proof in every entry of a retained-candidate list. -/
def includeList {C : Type v} {S : Finset C} {K : Nat}
    (L : KList K {c : C // c ∈ S}) : KList K C :=
  fun i ↦ (L i).1

@[simp]
theorem includeList_apply {C : Type v} {S : Finset C} {K : Nat}
    (L : KList K {c : C // c ∈ S}) (i : Fin K) :
    includeList L i = (L i).1 := rfl

/-- Uniform sampling commutes with forgetting the candidate-subtype proof. -/
theorem toLottery_includeList
    {C : Type v} [Fintype C] {S : Finset C} {K : Nat}
    (L : KList K {c : C // c ∈ S}) (hK : 0 < K) :
    (includeList L).toLottery hK =
      (L.toLottery hK).map (fun c : {c : C // c ∈ S} ↦ c.1) := by
  unfold includeList KList.toLottery
  rw [PMF.map_comp]
  rfl

/-- The social cost of an included uniform list is unchanged by candidate
restriction. -/
theorem lotterySocialCost_includeList
    {V : Type u} {C : Type v} {sigma : Profile V C}
    [Fintype V] [Nonempty V] [Fintype C]
    (S : Finset C) (d : ConsistentPseudoMetric sigma)
    {K : Nat} (L : KList K {c : C // c ∈ S}) (hK : 0 < K) :
    lotterySocialCost d ((includeList L).toLottery hK) =
      lotterySocialCost (restrictMetric S d) (L.toLottery hK) := by
  letI : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  change Lottery.expectation
      (PMF.map (includeList L) (PMF.uniformOfFintype (Fin K)))
        (candidateSocialCost d) =
    Lottery.expectation
      (PMF.map L (PMF.uniformOfFintype (Fin K)))
        (candidateSocialCost (restrictMetric S d))
  rw [RandomDictatorship.expectation_map_uniform_eq_finiteAverage,
    RandomDictatorship.expectation_map_uniform_eq_finiteAverage]
  apply congrArg finiteAverage
  funext i
  exact (restrictMetric_candidateSocialCost S d (L i)).symm

/-- Threshold regularity on a finite set becomes ordinary regularity on its
candidate subtype. -/
theorem restrictProfile_regular
    {V : Type u} {C : Type v}
    [Fintype V] [Nonempty V]
    (sigma : Profile V C) (theta : Real) (S : Finset C)
    (hregular : IsThetaRegularOn sigma theta S) :
    IsThetaRegularOn (restrictProfile sigma S) theta Finset.univ := by
  intro a _ha b _hb hab
  have hval : (a : C) ≠ b := by
    intro h
    apply hab
    exact Subtype.ext h
  have h := hregular a.2 b.2 hval
  rw [pairwiseFraction, if_neg hab]
  rw [pairwiseFraction, if_neg hval] at h
  simpa only [pairwiseVote, ranksAbove_restrictProfile_iff] using h

end

end MetricVoting.Upstream


