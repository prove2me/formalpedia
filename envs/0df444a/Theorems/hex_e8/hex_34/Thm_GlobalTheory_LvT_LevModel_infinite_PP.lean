-- Prove2me | Theorems.hex_e8.hex_34.Thm_GlobalTheory_LvT_LevModel_infinite_PP
-- name    : GlobalTheory.LvT.LevModel.infinite_PP
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:48:34.080908+00:00
-- url     : https://prove2.me/theorems/e834d3a0-7cf3-47af-821e-ed862b325176
-- title:
--   Lev Model: infinite PP
-- statement:
--   The Lev Model construction uses the infinite PP property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/InfiniteGroup.lean#L263-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GlobalTwisting/InfiniteGroup.lean#L263-L306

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

theorem GlobalTheory.LvT.LevModel.infinite_PP (Lc : LocF q F) (a : Fin n) : Infinite (LocF.PP Lc n) := by sorry
