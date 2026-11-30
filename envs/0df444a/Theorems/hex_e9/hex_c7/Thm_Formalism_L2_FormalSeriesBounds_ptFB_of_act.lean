-- Prove2me | Theorems.hex_e9.hex_c7.Thm_Formalism_L2_FormalSeriesBounds_ptFB_of_act
-- name    : Formalism.L2.FormalSeriesBounds.ptFB_of_act
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:53:09.145585+00:00
-- url     : https://prove2.me/theorems/e9c7a1d2-ff71-4022-91ef-ca2a7844d200
-- title:
--   Formal Series Bounds: pt FB of act
-- statement:
--   The Formal Series Bounds construction uses the pt FB of act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePPTAvg.lean#L85-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePPTAvg.lean#L85-L86

import Definitions.hex_16.hex_19.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTFBSt
import Definitions.hex_ad.hex_03.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieGermI
import Definitions.hex_99.hex_5b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTAvg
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

theorem Formalism.L2.FormalSeriesBounds.ptFB_of_act (hEx : PTExFBSt) (hAct : OActTySt) (hLim : LimTySt) (hInd : IndSt) (hStab : HStabFBSt) : PTFBSt := by sorry
