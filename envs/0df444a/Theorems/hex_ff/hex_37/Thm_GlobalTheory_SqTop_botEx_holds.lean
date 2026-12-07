-- Prove2me | Theorems.hex_ff.hex_37.Thm_GlobalTheory_SqTop_botEx_holds
-- name    : GlobalTheory.SqTop.botEx_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:44:05.084172+00:00
-- url     : https://prove2.me/theorems/ff375e87-d086-51a2-bb67-da4fedb9929d
-- title:
--   Sq Top: bot Ex holds
-- statement:
--   The Sq Top construction uses the bot Ex holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BottomPairsExistBaseTuple.lean#L10-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BottomPairsExistBaseTuple.lean#L10-L16

import Definitions.hex_2e.hex_53.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FunKit
import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_0e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsBottomOfIsCoprime
import Definitions.hex_72.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottomPairsExistBaseTuple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SqTop Formalism.BasicNotions
open GlobalTheory GlobalTheory.SqTop

theorem GlobalTheory.SqTop.botEx_holds (_ : ∀ D, GlobalTheory.NormSum.Inp D) : BotEx := by sorry
