-- Prove2me | Theorems.hex_fc.hex_c6.Thm_CrystallineSemistableComparison_D_isLocalRing_Ob
-- name    : CrystallineSemistableComparison.D.isLocalRing_Ob
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:02:01.307293+00:00
-- url     : https://prove2.me/theorems/fcc69ced-a4f5-53db-9e14-8dc1c2e9b8e8
-- title:
--   D: is Local Ring Ob
-- statement:
--   The D construction uses the is Local Ring Ob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/WittExactSequences/InWmTeichmullerSubOne.lean#L38-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/WittExactSequences/InWmTeichmullerSubOne.lean#L38-L40

import Mathlib
import Definitions.hex_f6.hex_fa.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_DesAcrZero
import Definitions.hex_1e.hex_88.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_ForD
import Definitions.hex_8f.hex_7e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_InWmTeichmullerSubOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.D
variable (l : ℕ) [Fact l.Prime]

theorem CrystallineSemistableComparison.D.isLocalRing_Ob (h : ObFacts l) : IsLocalRing (Ob l) := by sorry
