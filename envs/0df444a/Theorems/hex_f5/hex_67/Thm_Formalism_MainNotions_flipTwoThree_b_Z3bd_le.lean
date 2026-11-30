-- Prove2me | Theorems.hex_f5.hex_67.Thm_Formalism_MainNotions_flipTwoThree_b_Z3bd_le
-- name    : Formalism.MainNotions.flipTwoThree.b_Z3bd_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:05:17.634902+00:00
-- url     : https://prove2.me/theorems/f5677cf5-a3f6-57ce-bd32-0ab7d53b159f
-- title:
--   flip Two Three: b Z3bd le
-- statement:
--   The flip Two Three construction uses the b Z3bd le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L37-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/IntegrableOfContinuousCircleMeasure.lean#L37-L64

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
open Formalism.HermitianLattices.TraceIntegrality Formalism.LogVandermondeBounds.flipTwoThree

theorem Formalism.MainNotions.flipTwoThree.b_Z3bd_le {n : ℕ} (c : ℝ) (lam : Fin (n + 1) → ℤ) (nu : Fin n → ℤ) (logT : ℝ) (h : Formalism.LogVandermondeBounds.flipTwoThree.Interlace lam nu) :
    Z3bd c lam nu logT ≤ MeanSquareTwistBound lam nu logT + (max c 1 - 1) * MeanSquareTwistBound lam nu 0 := by sorry
