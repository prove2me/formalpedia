-- Prove2me | Theorems.hex_f9.hex_5f.Thm_Formalism_MainNotions_flipTwoThree_weights_in_short_window
-- name    : Formalism.MainNotions.flipTwoThree.weights_in_short_window
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T13:07:46.721163+00:00
-- url     : https://prove2.me/theorems/f95ff13d-b84f-55a6-9191-688c30c87a80
-- title:
--   flip Two Three: weights in short window
-- statement:
--   The flip Two Three construction uses the weights in short window property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/SevenLogLeLOfPowerBound.lean#L303-L320
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/SevenLogLeLOfPowerBound.lean#L303-L320

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_29.hex_b9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SevenLogLeLOfPowerBound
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
open Formalism.BasicNotions Formalism.MainNotions

theorem Formalism.MainNotions.flipTwoThree.weights_in_short_window {D : D7} {L : SizeData₂ D} (P : ParameterChoice' D L) (hX : L.sc.x ≤ L.sc.X') (τ : D.what₂.Tau) :
    ∃ lo : ℝ, L.sc.w'' D.R.n ≤ lo ∧ (∀ j, 1 ≤ j → j ≤ D.R.m → lo ≤ wj D j τ ∧ wj D j τ ≤ lo + L.etaSz + 1) := by sorry
