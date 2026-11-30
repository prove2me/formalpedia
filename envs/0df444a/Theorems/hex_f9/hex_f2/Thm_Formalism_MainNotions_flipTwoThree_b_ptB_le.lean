-- Prove2me | Theorems.hex_f9.hex_f2.Thm_Formalism_MainNotions_flipTwoThree_b_ptB_le
-- name    : Formalism.MainNotions.flipTwoThree.b_ptB_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T21:05:58.644784+00:00
-- url     : https://prove2.me/theorems/f9f238c9-a777-5749-bd0b-f54d78e38458
-- title:
--   flip Two Three: b pt B le
-- statement:
--   The flip Two Three construction uses the b pt B le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L355-L368
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L355-L368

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
open Formalism.BasicNotions NumberField Finset

theorem Formalism.MainNotions.flipTwoThree.b_ptB_le (D : D7) (u : D.what₂.Word) (Cn : ℝ) (hB : BeOnBd D u Cn) :
    ptB D u ≤ Real.exp (∑ τ, (-((D.fm u).deg τ : ℝ) * Real.log (Tu D u) +
      Cn * D.R.N D.R.m * Real.log (((D.fm u).lam D.R.m τ).spread : ℝ) *
        (∑ i, ((min (leng ((D.fm u).lam D.R.m τ) i) (interlacingGapSum ((D.fm u).lam D.R.m τ) ((D.fm u).sg τ)) : ℤ) : ℝ)) +
      Real.log (dimV ((D.fm u).lam D.R.m τ).w))) := by sorry
