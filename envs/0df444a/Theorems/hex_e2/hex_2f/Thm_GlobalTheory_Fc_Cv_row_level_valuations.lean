-- Prove2me | Theorems.hex_e2.hex_2f.Thm_GlobalTheory_Fc_Cv_row_level_valuations
-- name    : GlobalTheory.Fc.Cv.row_level_valuations
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:22:26.8722+00:00
-- url     : https://prove2.me/theorems/e22f822a-75a1-5ecf-9401-cc5ff963f247
-- title:
--   Cv: row level valuations
-- statement:
--   The Cv construction uses the row level valuations property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LevelPrimeColumnValuationsBundlePointsOverColumn.lean#L11-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LevelPrimeColumnValuationsBundlePointsOverColumn.lean#L11-L19

import Mathlib
import Definitions.hex_c5.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AndLeft
import Definitions.hex_a1.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LevelPrimeColumnValuationsAtBundlePoints
import Definitions.hex_f9.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ClosingTrueCols
import Definitions.hex_82.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PropertyAtConstructedPointsOfTrueColumnsViewStatement
import Definitions.hex_8e.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelPrimeColumnValuationsBundlePointsOverColumn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc GlobalTheory.Fc.Cv NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Fc GlobalTheory.Fc.Cv

theorem GlobalTheory.Fc.Cv.row_level_valuations : ∀ (Q : V4.Slot), OverCols Q → ∀ (Bd : BdT) (Lk : LkT Bd), AllBundlePointProperties.LevelPrimeColumnValuationsAtBundlePoints Q Lk := by sorry
