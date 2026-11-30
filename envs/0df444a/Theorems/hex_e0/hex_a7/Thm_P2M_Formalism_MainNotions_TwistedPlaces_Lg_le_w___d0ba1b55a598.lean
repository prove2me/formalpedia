-- Prove2me | Theorems.hex_e0.hex_a7.Thm_P2M_Formalism_MainNotions_TwistedPlaces_Lg_le_w___d0ba1b55a598
-- name    : P2M_Formalism_MainNotions_TwistedPlaces_Lg_le_w___d0ba1b55a598
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:40:45.510695+00:00
-- url     : https://prove2.me/theorems/e0a78b1d-03e6-507c-8467-b2845504eb4d
-- title:
--   P2 M Formalism Main Notions Twisted Places Lg le w   d0ba1b55a598: P2 M Formalism Main Notions Twisted Places Lg le w   d0ba1b55a598
-- statement:
--   The P2 M Formalism Main Notions Twisted Places Lg le w   d0ba1b55a598 construction uses the P2 M Formalism Main Notions Twisted Places Lg le w   d0ba1b55a598 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L494-L525
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L494-L525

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

theorem P2M_Formalism_MainNotions_TwistedPlaces_Lg_le_w___d0ba1b55a598 : large₂ L ≤ L.sc.w'' D.R.n / L.sc.x := by sorry

alias «Formalism».«MainNotions».«TwistedPlaces».«Lg_le_w''» := P2M_Formalism_MainNotions_TwistedPlaces_Lg_le_w___d0ba1b55a598
