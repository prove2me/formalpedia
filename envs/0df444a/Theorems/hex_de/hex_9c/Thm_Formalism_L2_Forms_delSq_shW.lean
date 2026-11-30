-- Prove2me | Theorems.hex_de.hex_9c.Thm_Formalism_L2_Forms_delSq_shW
-- name    : Formalism.L2.Forms.delSq_shW
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T18:33:48.997712+00:00
-- url     : https://prove2.me/theorems/de9c8abf-09c2-4e27-a534-cbf763afe3e7
-- title:
--   Forms: del Sq sh W
-- statement:
--   The Forms construction uses the del Sq sh W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/DetShiftShW.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/DetShiftShW.lean#L31-L33

import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_5d.hex_e0.Def_Formalism_LocalToGlobal_HermitianForms_DetShiftShW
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
variable {N : ℕ}

theorem Formalism.L2.Forms.delSq_shW (R : Type) [CommRing R] (l : DomWeight N) (c : ℤ) : delSq R N (shW l c) = delSq R N l := by sorry
