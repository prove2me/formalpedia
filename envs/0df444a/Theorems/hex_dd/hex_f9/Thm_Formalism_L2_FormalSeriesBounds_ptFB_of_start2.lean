-- Prove2me | Theorems.hex_dd.hex_f9.Thm_Formalism_L2_FormalSeriesBounds_ptFB_of_start2
-- name    : Formalism.L2.FormalSeriesBounds.ptFB_of_start2
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:03:52.174777+00:00
-- url     : https://prove2.me/theorems/ddf92049-7ff2-5320-8893-51c1c20b6154
-- title:
--   Formal Series Bounds: pt FB of start2
-- statement:
--   The Formal Series Bounds construction uses the pt FB of start2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePPTEx.lean#L77-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePPTEx.lean#L77-L78

import Definitions.hex_2b.hex_fd.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePTyp
import Definitions.hex_7f.hex_d9.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePAllOps
import Definitions.hex_ad.hex_03.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieGermI
import Definitions.hex_12.hex_cb.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePIndAr
import Definitions.hex_68.hex_10.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePLimTy
import Definitions.hex_66.hex_fa.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePPTEx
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

theorem Formalism.L2.FormalSeriesBounds.ptFB_of_start2 (hS : AllStartFBSt) (hAct : OActTySt) (hStab : HStabFBSt) : PTFBSt := by sorry
