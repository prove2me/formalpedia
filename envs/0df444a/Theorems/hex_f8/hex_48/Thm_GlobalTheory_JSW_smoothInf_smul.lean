-- Prove2me | Theorems.hex_f8.hex_48.Thm_GlobalTheory_JSW_smoothInf_smul
-- name    : GlobalTheory.JSW.smoothInf_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T17:53:47.735276+00:00
-- url     : https://prove2.me/theorems/f848f358-f37a-5a54-905a-3a5bdbe7ce9d
-- title:
--   JSW: smooth Inf smul
-- statement:
--   The JSW construction uses the smooth Inf smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsAddHaarMeasureVolumeLie.lean#L76-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsAddHaarMeasureVolumeLie.lean#L76-L81

import Mathlib
import Definitions.hex_36.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnrOutside
import Definitions.hex_f6.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAddHaarMeasureVolumeLie
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory
open scoped ContDiff
open GlobalTheory GlobalTheory.JSW
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
open GlobalTheory.CuspRep

theorem GlobalTheory.JSW.smoothInf_smul (f : Lie E a → ℂ) (c : ℂ) (φ : GA E a → ℂ) : smoothInf f (c • φ) = c • smoothInf f φ := by sorry
