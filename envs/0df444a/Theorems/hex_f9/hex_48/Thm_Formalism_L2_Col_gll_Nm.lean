-- Prove2me | Theorems.hex_f9.hex_48.Thm_Formalism_L2_Col_gll_Nm
-- name    : Formalism.L2.Col.gll_Nm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:45:40.161786+00:00
-- url     : https://prove2.me/theorems/f94869ff-bc13-5210-a56c-e25def64a133
-- title:
--   Col: gll Nm
-- statement:
--   The Col construction uses the gll Nm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedGlLev.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedGlLev.lean#L18-L19

import Definitions.hex_59.hex_11.Def_Formalism_LocalToGlobal_Columns_TiedGlMat
import Definitions.hex_f5.hex_e7.Def_Formalism_LocalToGlobal_Columns_RecLevelDiv
import Definitions.hex_51.hex_4d.Def_Formalism_LocalToGlobal_HermitianForms_FormsTied
import Definitions.hex_fd.hex_55.Def_Formalism_LocalToGlobal_Columns_TiedGlLev
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions (Ranks)
open Formalism.L2.Forms (InJ aOf skipOf fcOf)

theorem Formalism.L2.Col.gll_Nm (R : Ranks) : R.N R.m = R.r + R.m * R.t + 1 := by sorry
