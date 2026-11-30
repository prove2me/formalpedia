-- Prove2me | Theorems.hex_e5.hex_65.Thm_P2M_Formalism_L2_Forms_half_gap__f32c3b9c300b
-- name    : P2M_Formalism_L2_Forms_half_gap__f32c3b9c300b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:00:41.433462+00:00
-- url     : https://prove2.me/theorems/e565649a-f769-5e2c-a5c9-c5dc8f6708e0
-- title:
--   P2 M Formalism L2 Forms half gap  f32c3b9c300b: P2 M Formalism L2 Forms half gap  f32c3b9c300b
-- statement:
--   The P2 M Formalism L2 Forms half gap  f32c3b9c300b construction uses the P2 M Formalism L2 Forms half gap  f32c3b9c300b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/Interlace.lean#L38-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/Interlace.lean#L38-L47

import Definitions.hex_51.hex_4d.Def_Formalism_LocalToGlobal_HermitianForms_FormsTied
import Definitions.hex_70.hex_30.Def_Formalism_LocalToGlobal_HermitianForms_Interlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Forms
open Formalism.BasicNotions

theorem P2M_Formalism_L2_Forms_half_gap__f32c3b9c300b (a b : ℚ) (ha : ∃ z : ℤ, a = z + 1 / 2) (hb : ∃ z : ℤ, b = z) (hab : a < b) : a + 1 / 2 ≤ b := by sorry

alias «Formalism».«L2».«Forms».«half_gap'» := P2M_Formalism_L2_Forms_half_gap__f32c3b9c300b
