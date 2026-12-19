-- Prove2me | Theorems.hex_f2.hex_dc.Thm_CrystallineSemistableComparison_Out_cstSmooth_of_side
-- name    : CrystallineSemistableComparison.Out.cstSmooth_of_side
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T14:45:07.101875+00:00
-- url     : https://prove2.me/theorems/f2dc364b-6cc6-5a33-ae35-178cc5482c7b
-- title:
--   Out: cst Smooth of side
-- statement:
--   The Out construction uses the cst Smooth of side property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/OutBridge.lean#L8-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/OutBridge.lean#L8-L8

import Definitions.hex_55.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CstSmooth
import Definitions.hex_0b.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_CstSmooth2
import Definitions.hex_e0.hex_67.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_OutBridge
import Theorems.hex_31.hex_21.Thm_CrystallineSemistableComparison_cstSmooth_of_side

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Out

theorem CrystallineSemistableComparison.Out.cstSmooth_of_side (h : EtSideS) : CstSmooth := by sorry
