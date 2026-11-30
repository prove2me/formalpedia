-- Prove2me | Theorems.hex_fb.hex_35.Thm_GlobalTheory_CompanionTheory_RCalc_ByParts_lg_le_lg_mul
-- name    : GlobalTheory.CompanionTheory.RCalc.ByParts.lg_le_lg_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:09:33.086289+00:00
-- url     : https://prove2.me/theorems/fb3518e4-c572-56fc-b65c-bf9fc8d358ae
-- title:
--   By Parts: lg le lg mul
-- statement:
--   The By Parts construction uses the lg le lg mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousOnFderivApply.lean#L100-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousOnFderivApply.lean#L100-L107

import Mathlib
import Definitions.hex_15.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableAtOfSmooth
import Definitions.hex_ef.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionFactsHoldStatement
import Definitions.hex_73.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeneralLinearGroupUnimodularStatement
import Definitions.hex_ac.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOnFderivApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set Filter Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RCalc GlobalTheory.CompanionTheory.RCalc.ByParts
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RCalc.ByParts.lg_le_lg_mul (hL : LgFacts) (y : G n) {x : Mat n} (hx : x ∈ GLs n) : lg y.val ≤ lg (y.val * x) + lg x := by sorry
