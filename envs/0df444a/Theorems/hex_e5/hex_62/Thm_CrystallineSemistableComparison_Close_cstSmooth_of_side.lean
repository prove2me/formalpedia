-- Prove2me | Theorems.hex_e5.hex_62.Thm_CrystallineSemistableComparison_Close_cstSmooth_of_side
-- name    : CrystallineSemistableComparison.Close.cstSmooth_of_side
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T14:48:17.99558+00:00
-- url     : https://prove2.me/theorems/e5622f60-6e4c-55ea-bd18-b33e4027b8b9
-- title:
--   Close: cst Smooth of side
-- statement:
--   The Close construction uses the cst Smooth of side property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/CstSmoothOfSide.lean#L5-L5
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/CstSmoothOfSide.lean#L5-L5

import Definitions.hex_e0.hex_67.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_OutBridge
import Definitions.hex_ba.hex_56.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_CstSmoothOfSide
import Theorems.hex_f2.hex_dc.Thm_CrystallineSemistableComparison_Out_cstSmooth_of_side
import Theorems.hex_31.hex_21.Thm_CrystallineSemistableComparison_cstSmooth_of_side

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison CrystallineSemistableComparison.Close

theorem CrystallineSemistableComparison.Close.cstSmooth_of_side (h : CrystallineSemistableComparison.Out.EtSideS) : CrystallineSemistableComparison.Out.CstSmooth := by sorry
