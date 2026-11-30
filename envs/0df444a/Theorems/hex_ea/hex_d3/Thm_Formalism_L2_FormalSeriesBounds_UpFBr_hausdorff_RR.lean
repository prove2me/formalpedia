-- Prove2me | Theorems.hex_ea.hex_d3.Thm_Formalism_L2_FormalSeriesBounds_UpFBr_hausdorff_RR
-- name    : Formalism.L2.FormalSeriesBounds.UpFBr.hausdorff_RR
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:16:07.334108+00:00
-- url     : https://prove2.me/theorems/ead37ca3-1ba8-4582-bfe4-7a4967e05de4
-- title:
--   Up FBr: hausdorff RR
-- statement:
--   The Up FBr construction uses the hausdorff RR property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTieUpFBrRP.lean#L175-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTieUpFBrRP.lean#L175-L187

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

theorem Formalism.L2.FormalSeriesBounds.UpFBr.hausdorff_RR : IsHausdorff (Ideal.span {((V.l : ℕ) : V.RR)}) V.RR := by sorry
