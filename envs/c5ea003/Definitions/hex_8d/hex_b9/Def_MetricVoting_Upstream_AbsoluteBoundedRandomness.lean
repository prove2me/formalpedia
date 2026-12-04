-- Prove2me | Definitions.hex_8d.hex_b9.Def_MetricVoting_Upstream_AbsoluteBoundedRandomness
-- name    : MetricVoting_Upstream_AbsoluteBoundedRandomness
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T06:58:19.171972+00:00
-- url     : https://prove2.me/theorems/8db9876b-882d-539e-a804-bc4fa4076c85
-- title:
--   Absolute bounded-randomness closure
-- statement:
--   This module is the final universe-polymorphic interface for the upstream
--   bounded-randomness construction.  The numerical gap is fixed independently
--   of voters, candidates, and profiles.  The concrete absolute list length and
--   profile witness are assembled below from the Maximal and pruned Stable
--   components.

import Definitions.hex_a7.hex_49.Def_MetricVoting_Gibbs_Absolute
import Definitions.hex_80.hex_6d.Def_MetricVoting_Upstream_BoundedRandomnessAssembly
import Definitions.hex_84.hex_c2.Def_MetricVoting_Upstream_NumericDisplayClaims
import Definitions.hex_06.hex_d7.Def_MetricVoting_Upstream_PrunedStableExistence

/-!
# Absolute bounded-randomness closure

This module is the final universe-polymorphic interface for the upstream
bounded-randomness construction.  The numerical gap is fixed independently
of voters, candidates, and profiles.  The concrete absolute list length and
profile witness are assembled below from the Maximal and pruned Stable
components.
-/

set_option autoImplicit false

namespace MetricVoting.Upstream

open scoped ENNReal

noncomputable section

universe u v

/-- Distortion improvement retained after rationally rounding the mixing
weight. -/
def absoluteDistortionGap : Real := boundedRandomnessFixedGap / 2

theorem absoluteDistortionGap_mem :
    absoluteDistortionGap ∈ Set.Ioc (0 : Real) 2 := by
  exact roundedGap_mem

/-- Energy gap obtained from the biased-metric characterization. -/
def absoluteGoodListGap : Real := absoluteDistortionGap / 2

theorem absoluteGoodListGap_mem :
    absoluteGoodListGap ∈ Set.Ioc (0 : Real) 1 := by
  constructor
  · exact div_pos absoluteDistortionGap_mem.1 (by norm_num)
  · unfold absoluteGoodListGap
    exact (div_le_iff₀ (by norm_num : (0 : Real) < 2)).2
      (by simpa using absoluteDistortionGap_mem.2)

/-- The Gibbs distortion improvement induced by the absolute energy gap is
strictly larger than the exact rational form of `5.9·10⁻⁹`. -/
theorem absoluteGibbsGap_gt_displayedGap :
    (59 : Real) / 10000000000 < 7 * absoluteGoodListGap / 4 := by
  have h := explicitDistortionGap
  unfold absoluteGoodListGap absoluteDistortionGap
  nlinarith

/-- Package any genuinely uniform profile-level list theorem as absolute
bounded-randomness data.  The concrete closure below instantiates this helper
with one fixed list length. -/
def absoluteBoundedRandomnessDataOf
    (K : Nat) (hK : 0 < K)
    (hguarantee : ∀ (C : Type v) [Fintype C] [Nonempty C],
      Gibbs.UniformBoundedRandomnessHypothesis.{u, v}
        C K hK absoluteDistortionGap) :
    Gibbs.AbsoluteBoundedRandomnessData.{u, v} where
  listLength := K
  listLength_pos := hK
  distortionGap := absoluteDistortionGap
  distortionGap_mem := absoluteDistortionGap_mem
  guarantee := hguarantee

/-- The fixed Maximal-list input needed by the final assembly.  The candidate
type is fixed, while the voter type, profile, and consistent pseudometric vary
uniformly. -/
def UniformMaximalComponentHypothesis
    (C : Type v) (KMax : Nat) (hKMax : 0 < KMax) : Prop :=
  ∀ {V : Type u} [Fintype V] [Nonempty V] [Fintype C] [Nonempty C],
    ∀ sigma : Profile V C, ∃ maximalList : KList KMax C,
      (∀ d : ConsistentPseudoMetric sigma,
        IsStronglyConsistentMetric d boundedStableAlpha boundedStableTheta →
          lotterySocialCost d (maximalList.toLottery hKMax) ≤
            strongMaximalBound * optimalSocialCost d) ∧
      (∀ d : ConsistentPseudoMetric sigma,
        ¬ IsStronglyConsistentMetric d boundedStableAlpha boundedStableTheta →
          lotterySocialCost d (maximalList.toLottery hKMax) ≤
            inconsistentMaximalBound * optimalSocialCost d)

/-- Absolute output length obtained by repeating the Maximal and pruned lists
to a common length and using the manuscript's rational mixing denominator. -/
def mixedBoundedRandomnessListLength (KMax : Nat) : Nat :=
  manuscriptRoundingDenominator * (KMax * boundedPrunedListLength)

theorem mixedBoundedRandomnessListLength_pos
    (KMax : Nat) (hKMax : 0 < KMax) :
    0 < mixedBoundedRandomnessListLength KMax := by
  have hq : 0 < manuscriptRoundingDenominator :=
    lt_trans (by norm_num) one_billion_lt_manuscriptRoundingDenominator
  exact Nat.mul_pos hq (Nat.mul_pos hKMax boundedPrunedListLength_pos)

/-- A uniform fixed-length Maximal component, combined with the already
closed pruned Stable component, gives the manuscript's uniform bounded-
randomness hypothesis. -/
theorem uniformBoundedRandomness_of_maximalComponents
    (C : Type v) (KMax : Nat) (hKMax : 0 < KMax)
    (hmaximal : UniformMaximalComponentHypothesis.{u, v}
      C KMax hKMax) :
    Gibbs.UniformBoundedRandomnessHypothesis.{u, v}
      C (mixedBoundedRandomnessListLength KMax)
        (mixedBoundedRandomnessListLength_pos KMax hKMax)
        absoluteDistortionGap := by
  intro V _ _ _ _ sigma
  obtain ⟨maximalList, hstrongMaximal, hinconsistentMaximal⟩ :=
    hmaximal sigma
  obtain ⟨prunedList, hstrongPruned, huniversalPruned⟩ :=
    exists_boundedPrunedStableList sigma
  have hq : 0 < manuscriptRoundingDenominator :=
    lt_trans (by norm_num) one_billion_lt_manuscriptRoundingDenominator
  have hround :
      |(manuscriptRoundingNumerator : Real) /
          manuscriptRoundingDenominator -
          boundedRandomnessMu boundedRandomnessL| ≤
        boundedRandomnessFixedGap / 32 :=
    manuscriptRounding_error_bound.1.trans
      manuscriptRounding_error_bound.2
  obtain ⟨mixedList, hmixed⟩ :=
    exists_rationalMixLists_boundedRandomness sigma
      manuscriptRoundingNumerator manuscriptRoundingDenominator
      manuscriptRoundingNumerator_le_denominator hq hKMax
      boundedPrunedListLength_pos maximalList prunedList
      (fun d ↦ IsStronglyConsistentMetric d
        boundedStableAlpha boundedStableTheta)
      hstrongMaximal hstrongPruned hinconsistentMaximal
      (fun d _ ↦ huniversalPruned d) hround
  refine ⟨mixedList, ?_⟩
  simpa [mixedBoundedRandomnessListLength, absoluteDistortionGap] using hmixed

/-- Universe-polymorphic absolute data packaged from one fixed Maximal list
length and its profile-wise component theorem. -/
def absoluteBoundedRandomnessData_of_maximalComponents
    (KMax : Nat) (hKMax : 0 < KMax)
    (hmaximal : ∀ C : Type v,
      UniformMaximalComponentHypothesis.{u, v} C KMax hKMax) :
    Gibbs.AbsoluteBoundedRandomnessData.{u, v} :=
  absoluteBoundedRandomnessDataOf
    (mixedBoundedRandomnessListLength KMax)
    (mixedBoundedRandomnessListLength_pos KMax hKMax)
    (fun C ↦ uniformBoundedRandomness_of_maximalComponents
      C KMax hKMax (hmaximal C))

end

end MetricVoting.Upstream


