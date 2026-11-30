-- Prove2me | Theorems.hex_ee.hex_30.Thm_P2M_Formalism_MainNotions_TwistedPlaces_bT_le_two_mul_b__9b5640bdd37d
-- name    : P2M_Formalism_MainNotions_TwistedPlaces_bT_le_two_mul_b__9b5640bdd37d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:40:15.416485+00:00
-- url     : https://prove2.me/theorems/ee303483-6e6a-5c7e-bb42-b03d8ad0d055
-- title:
--   P2 M Formalism Main Notions Twisted Places b T le two mul b  9b5640bdd37d: P2 M Formalism Main Notions Twisted Places b T le two mul b  9b5640bdd37d
-- statement:
--   The P2 M Formalism Main Notions Twisted Places b T le two mul b  9b5640bdd37d construction uses the P2 M Formalism Main Notions Twisted Places b T le two mul b  9b5640bdd37d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L142-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L142-L170

import Definitions.hex_48.hex_e9.Def_Formalism_SharpRestriction_LevelLetterCocycles_MemPrimesOverOfMem
import Definitions.hex_cb.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_NEqRZeroMulXPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7}
variable (L : SizeData₂ D)

theorem P2M_Formalism_MainNotions_TwistedPlaces_bT_le_two_mul_b__9b5640bdd37d (P : ParameterChoice' D L) (t : D.host.TT) : (L.bT t : ℝ) ≤ 2 * L.sc.b' := by sorry

alias «Formalism».«MainNotions».«TwistedPlaces».«bT_le_two_mul_b'» := P2M_Formalism_MainNotions_TwistedPlaces_bT_le_two_mul_b__9b5640bdd37d
