-- Prove2me | Theorems.hex_f9.hex_0c.Thm_Formalism_MainNotions_flipTwoThree_rot_mp
-- name    : Formalism.MainNotions.flipTwoThree.rot_mp
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:12:53.964149+00:00
-- url     : https://prove2.me/theorems/f90cc17f-2fb4-4bfc-aef3-6ecb89b99f78
-- title:
--   flip Two Three: rot mp
-- statement:
--   The flip Two Three construction uses the rot mp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L2994-L2998
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L2994-L2998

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

theorem Formalism.MainNotions.flipTwoThree.rot_mp (ι : Type) [Fintype ι] (θ : ℝ) :
    MeasurePreserving (fun (w : ι → ℂ) g => cexp ((θ : ℂ) * I) * w g) volume volume := by sorry
