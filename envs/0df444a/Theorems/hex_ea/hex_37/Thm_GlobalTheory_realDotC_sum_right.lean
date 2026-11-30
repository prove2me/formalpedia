-- Prove2me | Theorems.hex_ea.hex_37.Thm_GlobalTheory_realDotC_sum_right
-- name    : GlobalTheory.realDotC_sum_right
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:35:02.165878+00:00
-- url     : https://prove2.me/theorems/ea374968-9aee-4137-89ea-3c29a3b5d93d
-- title:
--   Global Theory: real Dot C sum right
-- statement:
--   The Global Theory construction uses the real Dot C sum right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousOnCoordsOfLinearIndependent.lean#L14-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousOnCoordsOfLinearIndependent.lean#L14-L20

import Mathlib
import Definitions.hex_d1.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOnCoordsOfLinearIndependent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory
open Matrix

theorem GlobalTheory.realDotC_sum_right {g m : ℕ} (u : Fin g → ℂ) (x : Fin m → ℝ) (μ : Fin m → Fin g → ℂ) :
    realDotC u (∑ i, x i • μ i) = ∑ i, x i * realDotC u (μ i) := by sorry
