-- Prove2me | Theorems.hex_f2.hex_21.Thm_Formalism_L2_FormalSeriesBounds_UpFBr_vmOf_l
-- name    : Formalism.L2.FormalSeriesBounds.UpFBr.vmOf_l
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:17:03.632686+00:00
-- url     : https://prove2.me/theorems/f221d119-c47c-4453-b6f4-ca72252b5fd2
-- title:
--   Up FBr: vm Of l
-- statement:
--   The Up FBr construction uses the vm Of l property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTieUpFBrRP.lean#L85-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTieUpFBrRP.lean#L85-L91

import Definitions.hex_ef.hex_c2.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBrR
import Definitions.hex_30.hex_38.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBrRP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.UpFBr
open ValuationFitting
variable {C : Type} [Field C] (V : VF C)
variable {V}
variable (V)
variable {V}
variable (V)
variable {V}

theorem Formalism.L2.FormalSeriesBounds.UpFBr.vmOf_l : vmOf V (V.l : C) = bb V := by sorry
