-- Prove2me | Theorems.hex_e9.hex_6d.Thm_UpperTheory_ConvolutionTheory_K_intEst
-- name    : UpperTheory.ConvolutionTheory.K.intEst
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:24:41.863058+00:00
-- url     : https://prove2.me/theorems/e96d0bba-6771-52a5-9110-d9e7397ee460
-- title:
--   K: int Est
-- statement:
--   The K construction uses the int Est property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/IntEst.lean#L5-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/ConvolutionKernels/IntEst.lean#L5-L37

import Mathlib
import Definitions.hex_90.hex_41.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_IntEst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory

theorem UpperTheory.ConvolutionTheory.K.intEst :
    ∀ {X : Type} [MeasurableSpace X] (ν : Measure X) [IsFiniteMeasure ν] (h : X → ℝ) (k c o : X → ℂ) (Z A B : ℝ),
      Measurable h → Integrable c ν → AEStronglyMeasurable o ν → 0 ≤ A → 0 ≤ B → (∀ x, k x = c x + o x) → (∀ x, Z < h x → k x = 0) →
      (∀ x, h x ≤ Z → ‖o x‖ ≤ A) → (∀ x, Z < h x → ‖c x‖ ≤ B) →
      ‖∫ x, k x ∂ν - ∫ x, c x ∂ν‖ ≤ ν.real Set.univ * A + ν.real Set.univ * B := by sorry
