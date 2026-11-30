-- Prove2me | Theorems.hex_e5.hex_32.Thm_GroundTheory_Global_norm_isometryEquivRealOfIsReal
-- name    : GroundTheory.Global.norm_isometryEquivRealOfIsReal
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:52:45.482122+00:00
-- url     : https://prove2.me/theorems/e5320db1-2507-5341-8925-4c8f7c193fa8
-- title:
--   Global: norm isometry Equiv Real Of Is Real
-- statement:
--   The Global construction uses the norm isometry Equiv Real Of Is Real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/GlobalZetaInfinite.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/GlobalZetaInfinite.lean#L18-L20

import Mathlib
import Definitions.hex_18.hex_d1.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasure
import Definitions.hex_aa.hex_98.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhat
import Definitions.hex_ad.hex_08.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaInfinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter MeasureTheory NumberField.mixedEmbedding
open scoped NumberField.AdeleRing ENNReal NNReal SchwartzMap Classical
open GroundTheory GroundTheory.Global
noncomputable section
open InfinitePlace InfinitePlace.Completion
variable {K : Type*} [Field K]

theorem GroundTheory.Global.norm_isometryEquivRealOfIsReal {w : InfinitePlace K} (hw : w.IsReal) (z : w.Completion) :
    ‖isometryEquivRealOfIsReal hw z‖ = ‖z‖ := by sorry
