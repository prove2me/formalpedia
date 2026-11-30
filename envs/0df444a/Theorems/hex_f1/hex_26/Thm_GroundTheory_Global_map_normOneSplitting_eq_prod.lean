-- Prove2me | Theorems.hex_f1.hex_26.Thm_GroundTheory_Global_map_normOneSplitting_eq_prod
-- name    : GroundTheory.Global.map_normOneSplitting_eq_prod
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T02:53:53.467352+00:00
-- url     : https://prove2.me/theorems/f126678c-ea77-5398-9ebd-e0ceb2823ec0
-- title:
--   Global: map norm One Splitting eq prod
-- statement:
--   The Global construction uses the map norm One Splitting eq prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/IdeleMeasureNormOne.lean#L375-L377
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/IdeleMeasureNormOne.lean#L375-L377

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

theorem GroundTheory.Global.map_normOneSplitting_eq_prod (w : InfinitePlace K) :
    (ideleMeasure K).map (normOneSplitting w) = (normOneMeasure K).prod posRealMeasure := by sorry
