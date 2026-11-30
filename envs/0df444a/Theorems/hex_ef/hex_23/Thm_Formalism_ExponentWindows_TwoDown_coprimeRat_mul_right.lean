-- Prove2me | Theorems.hex_ef.hex_23.Thm_Formalism_ExponentWindows_TwoDown_coprimeRat_mul_right
-- name    : Formalism.ExponentWindows.TwoDown.coprimeRat_mul_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T19:34:12.770607+00:00
-- url     : https://prove2.me/theorems/ef232dd7-9d97-478a-b218-59c468ad695d
-- title:
--   Two Down: coprime Rat mul right
-- statement:
--   The Two Down construction uses the coprime Rat mul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LevelsModConstIffOfDownDown.lean#L268-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LevelsModConstIffOfDownDown.lean#L268-L273

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_1d.hex_37.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LevelsModConstIffOfDownDown
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
open Formalism.ExponentWindows.TwoDown
open PowerSeries
variable {O : Type} [CommRing O] (ϖ : O)

theorem Formalism.ExponentWindows.TwoDown.coprimeRat_mul_right {f g h : PowerSeries O} (h1 : CoprimeRat ϖ f g)
    (h2 : CoprimeRat ϖ f h) : CoprimeRat ϖ f (g * h) := by sorry
