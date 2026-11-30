-- Prove2me | Theorems.hex_f1.hex_10.Thm_Formalism_MainNotions_flipTwoThree_le_sq_of_le_sqrt_mul
-- name    : Formalism.MainNotions.flipTwoThree.le_sq_of_le_sqrt_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:05:48.33993+00:00
-- url     : https://prove2.me/theorems/f1105750-8d0c-5cb6-8b23-f912aeff2d60
-- title:
--   flip Two Three: le sq of le sqrt mul
-- statement:
--   The flip Two Three construction uses the le sq of le sqrt mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L1981-L1984
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L1981-L1984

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

theorem Formalism.MainNotions.flipTwoThree.le_sq_of_le_sqrt_mul {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) (h : t ≤ Real.sqrt t * r) : t ≤ r ^ 2 := by sorry
