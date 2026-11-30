-- Prove2me | Theorems.hex_f6.hex_a2.Thm_GlobalTheory_PrinTwo_DiffSpan_ball_congr
-- name    : GlobalTheory.PrinTwo.DiffSpan.ball_congr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:54:37.570571+00:00
-- url     : https://prove2.me/theorems/f6a29683-4b43-41cc-90d9-f3dd86fa69d2
-- title:
--   Diff Span: ball congr
-- statement:
--   The Diff Span construction uses the ball congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferenceSpanLeStableSubspace.lean#L73-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferenceSpanLeStableSubspace.lean#L73-L75

import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_43.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BallIndicatorSmallerBallsSumStatement
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferenceSpanLeStableSubspace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open GlobalTheory GlobalTheory.PrinTwo GlobalTheory.PrinTwo.DiffSpan
open GlobalTheory.PrinTwo
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.PrinTwo.DiffSpan.ball_congr (c : k) {r r' : kˣ} (h : valuation k (r : k) = valuation k (r' : k)) :
    ball c r = ball c r' := by sorry
