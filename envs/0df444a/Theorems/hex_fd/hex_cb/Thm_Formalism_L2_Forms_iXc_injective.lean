-- Prove2me | Theorems.hex_fd.hex_cb.Thm_Formalism_L2_Forms_iXc_injective
-- name    : Formalism.L2.Forms.iXc_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T15:16:16.532147+00:00
-- url     : https://prove2.me/theorems/fdcb3782-5c0f-5ce9-9b1b-5199cf507b7f
-- title:
--   Forms: i Xc injective
-- statement:
--   The Forms construction uses the i Xc injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedBrUnit.lean#L55-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedBrUnit.lean#L55-L60

import Definitions.hex_6f.hex_88.Def_Formalism_LocalToGlobal_HermitianForms_TiedBr
import Definitions.hex_cd.hex_b7.Def_Formalism_LocalToGlobal_HermitianForms_TiedBrUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Forms
open Formalism.BasicNotions Matrix
variable (D : D7)

theorem Formalism.L2.Forms.iXc_injective : Function.Injective (iXc D) := by sorry
