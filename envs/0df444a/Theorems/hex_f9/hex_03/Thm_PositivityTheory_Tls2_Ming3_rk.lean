-- Prove2me | Theorems.hex_f9.hex_03.Thm_PositivityTheory_Tls2_Ming3_rk
-- name    : PositivityTheory.Tls2.Ming3.rk
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:02:40.715107+00:00
-- url     : https://prove2.me/theorems/f90386c1-aeec-4e2c-997c-2eca6192bcae
-- title:
--   Ming3: rk
-- statement:
--   The Ming3 construction uses the rk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/GermIntegrals/DetNeZeroOfNearOne.lean#L56-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/GermIntegrals/DetNeZeroOfNearOne.lean#L56-L75

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_7e.hex_f1.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_DetNeZeroOfNearOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL ValuativeRel PositivityTheory.Tls2.Ming3
open PositivityTheory PositivityTheory.Tls2 PositivityTheory.Tls2.Ming3

theorem PositivityTheory.Tls2.Ming3.rk : RkSt := by sorry
