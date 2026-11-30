-- Prove2me | Theorems.hex_dc.hex_1c.Thm_Formalism_MainNotions_flipTwoThree_normSq_at_zero_le_circle_mean
-- name    : Formalism.MainNotions.flipTwoThree.normSq_at_zero_le_circle_mean
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:05:40.30713+00:00
-- url     : https://prove2.me/theorems/dc1ca46b-a0d2-512a-ae9c-0677000e13fd
-- title:
--   flip Two Three: norm Sq at zero le circle mean
-- statement:
--   The flip Two Three construction uses the norm Sq at zero le circle mean property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L2975-L2992
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L2975-L2992

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_76.hex_06.Def_Formalism_SharpRestriction_GlobalSchurBounds_IntegrableOfContinuousCircleMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions NumberField MeasureTheory Complex

theorem Formalism.MainNotions.flipTwoThree.normSq_at_zero_le_circle_mean (g : ℂ → ℂ) (hg : Differentiable ℂ g) :
    ENNReal.ofReal (‖g 0‖ ^ 2) ≤ ∫⁻ θ : ℝ, ENNReal.ofReal (‖g (cexp ((θ : ℂ) * I))‖ ^ 2) ∂mu1 := by sorry
