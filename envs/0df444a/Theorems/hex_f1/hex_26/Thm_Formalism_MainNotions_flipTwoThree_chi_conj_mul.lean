-- Prove2me | Theorems.hex_f1.hex_26.Thm_Formalism_MainNotions_flipTwoThree_chi_conj_mul
-- name    : Formalism.MainNotions.flipTwoThree.chi_conj_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:05:22.646484+00:00
-- url     : https://prove2.me/theorems/f126ca80-1a71-526b-8f28-e646569ef54c
-- title:
--   flip Two Three: chi conj mul
-- statement:
--   The flip Two Three construction uses the chi conj mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L2721-L2725
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L2721-L2725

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
open MeasureTheory Complex
variable {ι : Type} [Fintype ι]

theorem Formalism.MainNotions.flipTwoThree.chi_conj_mul (e e' : ι →₀ ℕ) (θ : ι → ℝ) :
    (starRingEnd ℂ) (chi e θ) * chi e' θ = ∏ g, E1 ((e' g : ℤ) - (e g : ℤ)) (θ g) := by sorry
