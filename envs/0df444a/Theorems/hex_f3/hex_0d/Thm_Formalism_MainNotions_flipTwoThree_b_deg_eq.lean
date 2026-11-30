-- Prove2me | Theorems.hex_f3.hex_0d.Thm_Formalism_MainNotions_flipTwoThree_b_deg_eq
-- name    : Formalism.MainNotions.flipTwoThree.b_deg_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:39:08.211583+00:00
-- url     : https://prove2.me/theorems/f30d9fed-afa2-528d-8a8c-a4b1ae71d28e
-- title:
--   flip Two Three: b deg eq
-- statement:
--   The flip Two Three construction uses the b deg eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L377-L382
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L377-L382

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

theorem Formalism.MainNotions.flipTwoThree.b_deg_eq (D : D7) (u : D.what₂.Word) (τ : D.what₂.Tau) :
    ((D.fm u).deg τ : ℝ) = ((∑ i, ((D.fm u).lam D.R.m τ).w i - ∑ i, ((D.fm u).sg τ).w i : ℤ) : ℝ) -
      (((D.R.m * (D.R.t + 1) / 2 : ℕ) : ℤ) : ℝ) := by sorry
