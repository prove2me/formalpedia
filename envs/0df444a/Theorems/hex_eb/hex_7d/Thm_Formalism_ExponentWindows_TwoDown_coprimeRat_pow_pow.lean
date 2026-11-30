-- Prove2me | Theorems.hex_eb.hex_7d.Thm_Formalism_ExponentWindows_TwoDown_coprimeRat_pow_pow
-- name    : Formalism.ExponentWindows.TwoDown.coprimeRat_pow_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T19:41:55.356987+00:00
-- url     : https://prove2.me/theorems/eb7d61dd-c6af-4173-a6be-9d887887eeb5
-- title:
--   Two Down: coprime Rat pow pow
-- statement:
--   The Two Down construction uses the coprime Rat pow pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LevelsModConstIffOfDownDown.lean#L281-L283
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LevelsModConstIffOfDownDown.lean#L281-L283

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

theorem Formalism.ExponentWindows.TwoDown.coprimeRat_pow_pow {f g : PowerSeries O} (h : CoprimeRat ϖ f g) (k m : ℕ) :
    CoprimeRat ϖ (f ^ k) (g ^ m) := by sorry
