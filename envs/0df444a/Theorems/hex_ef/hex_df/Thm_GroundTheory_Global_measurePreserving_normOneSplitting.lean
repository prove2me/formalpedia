-- Prove2me | Theorems.hex_ef.hex_df.Thm_GroundTheory_Global_measurePreserving_normOneSplitting
-- name    : GroundTheory.Global.measurePreserving_normOneSplitting
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T04:07:02.542758+00:00
-- url     : https://prove2.me/theorems/efdf9ef6-b8f1-4519-bd37-d2d35f99b9da
-- title:
--   Global: measure Preserving norm One Splitting
-- statement:
--   The Global construction uses the measure Preserving norm One Splitting property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/IdeleMeasureNormOne.lean#L379-L382
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/IdeleMeasureNormOne.lean#L379-L382

import Mathlib
import Definitions.hex_18.hex_d1.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasure
import Definitions.hex_f5.hex_c5.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasureNormOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter MeasureTheory TopologicalSpace Real
open scoped NumberField.AdeleRing ENNReal NNReal
open GroundTheory GroundTheory.Global
noncomputable section
open IdeleGroup
variable (K : Type*) [Field K] [NumberField K]
variable {K}

theorem GroundTheory.Global.measurePreserving_normOneSplitting (w : InfinitePlace K) :
    MeasurePreserving (normOneSplitting w) (ideleMeasure K)
      ((normOneMeasure K).prod posRealMeasure) := by sorry
