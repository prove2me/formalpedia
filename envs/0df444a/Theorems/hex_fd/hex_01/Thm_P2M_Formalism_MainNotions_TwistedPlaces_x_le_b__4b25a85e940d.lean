-- Prove2me | Theorems.hex_fd.hex_01.Thm_P2M_Formalism_MainNotions_TwistedPlaces_x_le_b__4b25a85e940d
-- name    : P2M_Formalism_MainNotions_TwistedPlaces_x_le_b__4b25a85e940d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:49:13.206136+00:00
-- url     : https://prove2.me/theorems/fd01b4fe-cb17-48dc-9017-d9ecbe4f25e0
-- title:
--   P2 M Formalism Main Notions Twisted Places x le b  4b25a85e940d: P2 M Formalism Main Notions Twisted Places x le b  4b25a85e940d
-- statement:
--   The P2 M Formalism Main Notions Twisted Places x le b  4b25a85e940d construction uses the P2 M Formalism Main Notions Twisted Places x le b  4b25a85e940d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L1041-L1053
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L1041-L1053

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
variable {D : D7} (L : SizeData₂ D)
variable {C : ℝ} (hC : 0 < C) (P : ParameterChoice' D L) (hPar : ParametersPolynomiallyBounded L C P) (hL : Large L.sc.x L.sc.eps C)
include hC P hPar hL

theorem P2M_Formalism_MainNotions_TwistedPlaces_x_le_b__4b25a85e940d : L.sc.x ≤ L.sc.b' := by sorry

alias «Formalism».«MainNotions».«TwistedPlaces».«x_le_b'» := P2M_Formalism_MainNotions_TwistedPlaces_x_le_b__4b25a85e940d
