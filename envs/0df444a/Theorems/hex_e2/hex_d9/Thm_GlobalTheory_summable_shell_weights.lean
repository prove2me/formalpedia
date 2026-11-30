-- Prove2me | Theorems.hex_e2.hex_d9.Thm_GlobalTheory_summable_shell_weights
-- name    : GlobalTheory.summable_shell_weights
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:42:24.683809+00:00
-- url     : https://prove2.me/theorems/e2d97aca-6cdf-42fd-9762-c11763f3d7dd
-- title:
--   Global Theory: summable shell weights
-- statement:
--   The Global Theory construction uses the summable shell weights property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TailLogIntegralBoundOfDistribution.lean#L7-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TailLogIntegralBoundOfDistribution.lean#L7-L18

import Mathlib
import Definitions.hex_e6.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TailLogIntegralBoundOfDistribution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexOrder Matrix
open MeasureTheory
open GlobalTheory

theorem GlobalTheory.summable_shell_weights (D : ℕ) :
    Summable (fun k : ℕ => ((k : ℝ) + 2) ^ (D + 1) / 2 ^ k) := by sorry
