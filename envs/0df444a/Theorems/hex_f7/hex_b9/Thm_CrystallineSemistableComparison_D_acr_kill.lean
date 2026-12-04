-- Prove2me | Theorems.hex_f7.hex_b9.Thm_CrystallineSemistableComparison_D_acr_kill
-- name    : CrystallineSemistableComparison.D.acr_kill
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T19:13:09.223037+00:00
-- url     : https://prove2.me/theorems/f7b97eb0-e742-52de-8424-e840f6bd1b69
-- title:
--   D: acr kill
-- statement:
--   The D construction uses the acr kill property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/WittExactSequences/DesAcrZero.lean#L99-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/WittExactSequences/DesAcrZero.lean#L99-L102

import Mathlib
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_72.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ObFacts
import Definitions.hex_30.hex_d0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_DesUnOne
import Definitions.hex_a0.hex_a2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ResKill
import Definitions.hex_6e.hex_08.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_SemilinearOfAdditive
import Definitions.hex_5d.hex_0a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_UDAuxFil
import Definitions.hex_f6.hex_fa.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_DesAcrZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory TensorProduct GroundTheory.PAdicHodge CrystallineSemistableComparison.CH
universe w v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.D
variable (l : ℕ) [Fact l.Prime]

theorem CrystallineSemistableComparison.D.acr_kill (A : PAlg l) (n : ℕ) (x : A.Acr n) : algebraMap (Ainf l) (Acris l) ((l : Ainf l) ^ n) • x = 0 := by sorry
