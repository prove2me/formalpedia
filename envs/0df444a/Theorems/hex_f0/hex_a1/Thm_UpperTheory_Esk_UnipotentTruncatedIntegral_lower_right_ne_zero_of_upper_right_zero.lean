-- Prove2me | Theorems.hex_f0.hex_a1.Thm_UpperTheory_Esk_UnipotentTruncatedIntegral_lower_right_ne_zero_of_upper_right_zero
-- name    : UpperTheory.Esk.UnipotentTruncatedIntegral.lower_right_ne_zero_of_upper_right_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:13:39.048849+00:00
-- url     : https://prove2.me/theorems/f0a1e9a3-b66e-4284-b7ef-734e0399a459
-- title:
--   Unipotent Truncated Integral: lower right ne zero of upper right zero
-- statement:
--   The Unipotent Truncated Integral construction uses the lower right ne zero of upper right zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/DiagonalTruncatedIntegral.lean#L28-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/DiagonalTruncatedIntegral.lean#L28-L29

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_58.hex_1a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_DiagonalTruncatedIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.UnipotentTruncatedIntegral
open UpperTheory.Esk

theorem UpperTheory.Esk.UnipotentTruncatedIntegral.lower_right_ne_zero_of_upper_right_zero {g : GL (Fin 2) ℝ} (h01 : g 0 1 = 0) : g 1 1 ≠ 0 := by sorry
