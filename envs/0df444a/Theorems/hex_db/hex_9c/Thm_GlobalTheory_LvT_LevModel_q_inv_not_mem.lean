-- Prove2me | Theorems.hex_db.hex_9c.Thm_GlobalTheory_LvT_LevModel_q_inv_not_mem
-- name    : GlobalTheory.LvT.LevModel.q_inv_not_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:41:18.545035+00:00
-- url     : https://prove2.me/theorems/db9c41b9-91f2-5308-af2d-9f9dfdbdcce2
-- title:
--   Lev Model: q inv not mem
-- statement:
--   The Lev Model construction uses the q inv not mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/InfiniteGroup.lean#L166-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/InfiniteGroup.lean#L166-L172

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_c5.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_InfiniteGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.LevModel
open Formalism.BasicNotions Classical
variable {q : ℕ} {F : Type} [Field F] {Lc : LocF q F} {n : ℕ}

theorem GlobalTheory.LvT.LevModel.q_inv_not_mem (Lc : LocF q F) : ((q : Lc.K))⁻¹ ∉ Lc.O := by sorry
