-- Prove2me | Theorems.hex_f9.hex_2d.Thm_Formalism_L2_FormalSeriesBounds_RowTiePKeyEig_keyEig_of
-- name    : Formalism.L2.FormalSeriesBounds.RowTiePKeyEig.keyEig_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:18:13.941772+00:00
-- url     : https://prove2.me/theorems/f92deb5c-2fc4-4b2b-a8d9-21779ae62d8f
-- title:
--   Row Tie PKey Eig: key Eig of
-- statement:
--   The Row Tie PKey Eig construction uses the key Eig of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePKeyEigD.lean#L14-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePKeyEigD.lean#L14-L59

import Definitions.hex_d8.hex_aa.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyEigC
import Definitions.hex_25.hex_13.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePKeyEigD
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
open Formalism.L2.FormalSeriesBounds.RowTiePKeyEig
open RowTiePE0 RowTiePKey

theorem Formalism.L2.FormalSeriesBounds.RowTiePKeyEig.keyEig_of (hT : TeichSt) (hJ : JointEigSt) : KeyEigSt := by sorry
