-- Prove2me | Theorems.hex_fa.hex_58.Thm_PositivityTheory_ThKCT_SchI_J_apply
-- name    : PositivityTheory.ThKCT.SchI.J_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:19:34.873068+00:00
-- url     : https://prove2.me/theorems/fa58a46f-7cbc-527c-9065-59a7af49b9bb
-- title:
--   Sch I: J apply
-- statement:
--   The Sch I construction uses the J apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/SchInt.lean#L43-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SmallCones/SchInt.lean#L43-L43

import Mathlib
import Definitions.hex_82.hex_5b.Def_Development_WeilBound_ThetaLifts_SmallCones_ThetaUniq
import Definitions.hex_8d.hex_fc.Def_Development_WeilBound_ThetaLifts_SmallCones_SchInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT
open PositivityTheory.ThKCT.SchI
open scoped ContDiff NNReal BoundedContinuousFunction
open MeasureTheory Filter Topology
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem PositivityTheory.ThKCT.SchI.J_apply (k j : ℕ) (f : SchwartzMap V ℂ) : J k j f = jet k j f := by sorry
