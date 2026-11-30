-- Prove2me | Theorems.hex_f4.hex_87.Thm_GlobalTheory_MeanDual_detNorm_mul
-- name    : GlobalTheory.MeanDual.detNorm_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T07:22:42.567045+00:00
-- url     : https://prove2.me/theorems/f4870eca-3c4e-4e60-98ba-f0f7928bcf91
-- title:
--   Mean Dual: det Norm mul
-- statement:
--   The Mean Dual construction uses the det Norm mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableSetDetNormPos.lean#L68-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MeasurableSetDetNormPos.lean#L68-L70

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_fb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetDetNormPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset
noncomputable section
open GlobalTheory GlobalTheory.MeanDual
open Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
variable (E : Type) [Field E] [NumberField E] (j : ℕ)

theorem GlobalTheory.MeanDual.detNorm_mul (g h : MatInf E j) : detNorm E j (g * h) = detNorm E j g * detNorm E j h := by sorry
