-- Prove2me | Theorems.hex_e5.hex_d3.Thm_Formalism_MainNotions_flipTwoThree_arith_log_constant_combination
-- name    : Formalism.MainNotions.flipTwoThree.arith_log_constant_combination
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:04:22.643637+00:00
-- url     : https://prove2.me/theorems/e5d31c99-090b-5dc9-b65b-0278dd56f0e6
-- title:
--   flip Two Three: arith log constant combination
-- statement:
--   The flip Two Three construction uses the arith log constant combination property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L2333-L2376
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L2333-L2376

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
open Formalism.BasicNotions NumberField

theorem Formalism.MainNotions.flipTwoThree.arith_log_constant_combination (C C1 Cd f m N N' Nm L lT lg : ℝ) (hf : 0 ≤ f) (hm : 1 ≤ m) (hN : 0 ≤ N) (hNN : N ≤ N')
    (hN' : 1 ≤ N') (hNm0 : 0 ≤ Nm) (hNm : Nm ≤ m * N') (hL : 0 ≤ L) (hT : 0 ≤ lT) (hg : 0 ≤ lg) :
    C1 * f * Nm ^ 2 * (L + lT + lg) + (C1 * f * Nm ^ 2 * (L + lT + lg) +
        (Cd * f * (m ^ 2 * N' + N * N') * (lT + lg) + C * f * m ^ 2 * N' ^ 2 * (L + lT + lg))) ≤
      (max C 0 + 2 * max C1 0 + 2 * |Cd|) * f * m ^ 2 * N' ^ 2 * (L + lT + lg) := by sorry
