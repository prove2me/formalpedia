-- Prove2me | Theorems.hex_f1.hex_77.Thm_Formalism_KernelCokernelLengths_ThicknessFirstBoundLogLemmas_coef_nonneg
-- name    : Formalism.KernelCokernelLengths.ThicknessFirstBoundLogLemmas.coef_nonneg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T19:35:58.958184+00:00
-- url     : https://prove2.me/theorems/f1772506-169e-491f-b6e9-d12cc80f128f
-- title:
--   Thickness First Bound Log Lemmas: coef nonneg
-- statement:
--   The Thickness First Bound Log Lemmas construction uses the coef nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/ThickA.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/ThickA.lean#L11-L12

import Definitions.hex_73.hex_38.Def_Formalism_JumpKernelCokernel_Statement
import Definitions.hex_b8.hex_f0.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_ThickA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.KernelCokernelLengths Formalism.KernelCokernelLengths.ThicknessFirstBoundLogLemmas
open Filter

theorem Formalism.KernelCokernelLengths.ThicknessFirstBoundLogLemmas.coef_nonneg (x : ℝ) (hx : 11 ≤ x) : 0 ≤ (2 * x - 1) / (x - 1) ^ 2 := by sorry
