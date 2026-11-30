-- Prove2me | Theorems.hex_e0.hex_a0.Thm_LevelStatements_Lv_splitCompl
-- name    : LevelStatements.Lv.splitCompl
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:49:53.683932+00:00
-- url     : https://prove2.me/theorems/e0a04559-698e-40ca-b701-1476daf1fc11
-- title:
--   Lv: split Compl
-- statement:
--   The Lv construction uses the split Compl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CyclotomicPowerSeries/MapEvalRingHomOfPiFamily.lean#L185-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/CyclotomicPowerSeries/MapEvalRingHomOfPiFamily.lean#L185-L190

import Definitions.hex_e2.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_ConstantCoeffAeval
import Definitions.hex_23.hex_1a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_CycloSimple
import Definitions.hex_54.hex_7a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_CycloDist
import Definitions.hex_f7.hex_f0.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_PiSeries
import Definitions.hex_0b.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_MapEvalRingHomOfPiFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LevelStatements LevelStatements.Lv
open PowerSeries IsLocalRing

theorem LevelStatements.Lv.splitCompl : SplitComplStatement := by sorry
