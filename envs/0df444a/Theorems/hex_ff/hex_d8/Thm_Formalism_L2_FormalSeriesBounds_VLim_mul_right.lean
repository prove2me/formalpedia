-- Prove2me | Theorems.hex_ff.hex_d8.Thm_Formalism_L2_FormalSeriesBounds_VLim_mul_right
-- name    : Formalism.L2.FormalSeriesBounds.VLim.mul_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:46:26.856137+00:00
-- url     : https://prove2.me/theorems/ffd82bdd-8261-5811-b044-3b4525f4ada5
-- title:
--   VLim: mul right
-- statement:
--   The VLim construction uses the mul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePPTAvg.lean#L39-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePPTAvg.lean#L39-L54

import Definitions.hex_16.hex_19.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTFBSt
import Definitions.hex_ad.hex_03.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieGermI
import Definitions.hex_99.hex_5b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTAvg
import Theorems.hex_9c.hex_35.Thm_Formalism_L2_FormalSeriesBounds_Van_mul_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
variable {C : Type} [Field C]

theorem Formalism.L2.FormalSeriesBounds.VLim.mul_right {V : VF C} {N : Type} {m : ℕ → ℕ → N → C} {m' : ℕ → N → C} (h : VLim V m m')
    (y : ℕ → N → C) : VLim V (fun k => m k * y) (m' * y) := by sorry
