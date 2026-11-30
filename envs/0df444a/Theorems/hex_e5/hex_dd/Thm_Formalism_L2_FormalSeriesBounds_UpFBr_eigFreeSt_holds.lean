-- Prove2me | Theorems.hex_e5.hex_dd.Thm_Formalism_L2_FormalSeriesBounds_UpFBr_eigFreeSt_holds
-- name    : Formalism.L2.FormalSeriesBounds.UpFBr.eigFreeSt_holds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:03:26.970922+00:00
-- url     : https://prove2.me/theorems/e5dd203e-9213-48ee-9f5a-520d5f8a5eae
-- title:
--   Up FBr: eig Free St holds
-- statement:
--   The Up FBr construction uses the eig Free St holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTieUpFBrEF.lean#L105-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTieUpFBrEF.lean#L105-L156

import Definitions.hex_3d.hex_c8.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBrS
import Mathlib
import Definitions.hex_4a.hex_28.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieUpFBrEF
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
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.UpFBr

theorem Formalism.L2.FormalSeriesBounds.UpFBr.eigFreeSt_holds : EigFreeSt := by sorry
