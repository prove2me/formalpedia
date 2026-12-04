-- Prove2me | Definitions.hex_a7.hex_49.Def_MetricVoting_Gibbs_Absolute
-- name    : MetricVoting_Gibbs_Absolute
-- status  : Definition
-- author  : @ssakaue
-- created : 2026-12-04T06:20:19.510689+00:00
-- url     : https://prove2.me/theorems/a74910c6-c4b6-5a06-a942-93bb11345786
-- title:
--   Absolute bounded-randomness data
-- statement:
--   The manuscript uses one list length and one positive distortion gap for every
--   finite candidate set.  Keeping the candidate type outside the data prevents a
--   candidate-dependent existential witness from being mistaken for an absolute
--   constant.  This module also gives the unconditional conversion from distortion
--   to the uniformly good-list hypothesis used by the Gibbs construction.

import Definitions.hex_42.hex_75.Def_MetricVoting_BiasedMetric_CharacterizationProof
import Definitions.hex_18.hex_70.Def_MetricVoting_Gibbs_BoundedRandomness

/-!
# Absolute bounded-randomness data

The manuscript uses one list length and one positive distortion gap for every
finite candidate set.  Keeping the candidate type outside the data prevents a
candidate-dependent existential witness from being mistaken for an absolute
constant.  This module also gives the unconditional conversion from distortion
to the uniformly good-list hypothesis used by the Gibbs construction.
-/

set_option autoImplicit false

namespace MetricVoting.Gibbs

noncomputable section

universe u v

/-- A single list length and distortion gap witnessing bounded randomness for
all finite nonempty candidate types in the chosen universes. -/
structure AbsoluteBoundedRandomnessData : Type (max (u + 1) (v + 1)) where
  listLength : Nat
  listLength_pos : 0 < listLength
  distortionGap : Real
  distortionGap_mem : distortionGap ∈ Set.Ioc (0 : Real) 2
  guarantee : ∀ (C : Type v) [Fintype C] [Nonempty C],
    UniformBoundedRandomnessHypothesis.{u, v}
      C listLength listLength_pos distortionGap

/-- Absolute data in the energy formulation consumed by the Gibbs rule. -/
structure AbsoluteGoodListData : Type (max (u + 1) (v + 1)) where
  listLength : Nat
  listLength_pos : 0 < listLength
  ratioGap : Real
  ratioGap_mem : ratioGap ∈ Set.Ioc (0 : Real) 1
  guarantee : ∀ (C : Type v) [Fintype C] [Nonempty C],
    UniformGoodListHypothesis.{u, v}
      C listLength listLength_pos ratioGap

/-- The biased-metric characterization converts one absolute bounded-
randomness witness into absolute good-list data, with ratio gap `ε / 2`. -/
def AbsoluteBoundedRandomnessData.toGoodListData
    (data : AbsoluteBoundedRandomnessData.{u, v}) :
    AbsoluteGoodListData.{u, v} where
  listLength := data.listLength
  listLength_pos := data.listLength_pos
  ratioGap := data.distortionGap / 2
  ratioGap_mem := by
    constructor
    · exact div_pos data.distortionGap_mem.1 (by norm_num)
    · linarith [data.distortionGap_mem.2]
  guarantee := by
    intro C _ _
    exact uniformGoodList_of_boundedRandomness
      data.listLength data.listLength_pos data.distortionGap
        data.distortionGap_mem (data.guarantee C)
          (BiasedMetric.uniformCharacterization C)

@[simp]
theorem AbsoluteBoundedRandomnessData.toGoodListData_listLength
    (data : AbsoluteBoundedRandomnessData.{u, v}) :
    data.toGoodListData.listLength = data.listLength := rfl

@[simp]
theorem AbsoluteBoundedRandomnessData.toGoodListData_ratioGap
    (data : AbsoluteBoundedRandomnessData.{u, v}) :
    data.toGoodListData.ratioGap = data.distortionGap / 2 := rfl

end

end MetricVoting.Gibbs


