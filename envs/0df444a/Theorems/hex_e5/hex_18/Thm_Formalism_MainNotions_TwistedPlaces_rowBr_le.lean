-- Prove2me | Theorems.hex_e5.hex_18.Thm_Formalism_MainNotions_TwistedPlaces_rowBr_le
-- name    : Formalism.MainNotions.TwistedPlaces.rowBr_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:39:41.930398+00:00
-- url     : https://prove2.me/theorems/e5188ad4-a133-5c5e-a9e7-e6ec9c4b7ec7
-- title:
--   Twisted Places: row Br le
-- statement:
--   The Twisted Places construction uses the row Br le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L1166-L1189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NEqRZeroMulXPow.lean#L1166-L1189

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

theorem Formalism.MainNotions.TwistedPlaces.rowBr_le {l : ℕ} (hl : 5 ≤ l) :
    rowBr L l ≤ hB L / (lA L * ((l : ℝ) - 1)) + (11 * L.sc.b' * (3 + Real.log (lA L)) + large₂ L) := by sorry
