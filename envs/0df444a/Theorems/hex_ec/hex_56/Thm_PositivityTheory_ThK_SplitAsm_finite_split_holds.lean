-- Prove2me | Theorems.hex_ec.hex_56.Thm_PositivityTheory_ThK_SplitAsm_finite_split_holds
-- name    : PositivityTheory.ThK.SplitAsm.finite_split_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:25:38.410037+00:00
-- url     : https://prove2.me/theorems/ec56966a-9810-5ac4-a132-f649510e7830
-- title:
--   Split Asm: finite split holds
-- statement:
--   The Split Asm construction uses the finite split holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CompactAveragingSplitting/EigenvectorLifting/SplitTop.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CompactAveragingSplitting/EigenvectorLifting/SplitTop.lean#L18-L21

import Definitions.hex_0d.hex_de.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitFin
import Definitions.hex_fb.hex_17.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_ExistsUpperProjectionInverseTranspose
import Definitions.hex_22.hex_0b.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_UpperProjectionInverseTransposeRightInverse
import Definitions.hex_07.hex_6f.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_InducedVanishOfVanishOnIntegral
import Definitions.hex_57.hex_15.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitCharacterFacts
import Definitions.hex_2d.hex_80.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_ValuationIntegersEqCompletion
import Definitions.hex_82.hex_1b.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfActs
import Definitions.hex_f6.hex_94.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_PfDict
import Definitions.hex_4f.hex_50.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.ThK PositivityTheory.ThK.SplitAsm
open PositivityTheory.ThK.SplitLoc PositivityTheory.ThK.SplitDict

theorem PositivityTheory.ThK.SplitAsm.finite_split_holds (hB : GlobalTheory.Published.BernsteinUnitaryProductIrreducible) : PositivityTheory.ThK.FinSplit := by sorry
