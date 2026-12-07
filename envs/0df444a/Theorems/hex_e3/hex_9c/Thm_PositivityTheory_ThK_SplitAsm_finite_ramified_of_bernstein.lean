-- Prove2me | Theorems.hex_e3.hex_9c.Thm_PositivityTheory_ThK_SplitAsm_finite_ramified_of_bernstein
-- name    : PositivityTheory.ThK.SplitAsm.finite_ramified_of_bernstein
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:28:38.003496+00:00
-- url     : https://prove2.me/theorems/e39cfcce-545a-58a4-82e2-369cce0e2f9c
-- title:
--   Split Asm: finite ramified of bernstein
-- statement:
--   The Split Asm construction uses the finite ramified of bernstein property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CompactAveragingSplitting/EigenvectorLifting/SplitTop.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CompactAveragingSplitting/EigenvectorLifting/SplitTop.lean#L14-L16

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

theorem PositivityTheory.ThK.SplitAsm.finite_ramified_of_bernstein (hB : GlobalTheory.Published.BernsteinUnitaryProductIrreducible) : PositivityTheory.ThK.FinRam := by sorry
