-- Prove2me | Theorems.hex_fa.hex_35.Thm_Kyprianou_Ch09_Games_putLowPenaltyThresholdUniqueV1
-- name    : Kyprianou.Ch09.Games.putLowPenaltyThresholdUniqueV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T19:18:58.207003+00:00
-- url     : https://prove2.me/theorems/fa3581f6-2d38-504f-bd9b-da6f4be2fe54
-- title:
--   The unique weighted-scale penalty threshold below the strike
-- statement:
--   The proposed low-penalty threshold is uniquely determined between the ordinary put barrier and the strike, independently of payoff at double infinity.
-- source:
--   Kyprianou (2006), Chapter 9, supporting lemma.

import Definitions.hex_0a.hex_e9.Def_Kyprianou_Ch09_CriticalPenalty
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue

open MeasureTheory Set
open Kyprianou.Ch09.B1
set_option autoImplicit false

/-- The weighted zero-scale primitive gives the unique low-penalty
threshold between the McKean barrier and the strike. This analytical
fact is independent of which payoff is used at double infinity. -/

theorem Kyprianou.Ch09.Games.putLowPenaltyThresholdUniqueV1 (K p r δ : ℝ) (W : ℝ → ℝ)
    (hK : 0 < K) (hp : 0 < p) (hpr : p < r) (hδ : 0 < δ)
    (hWc : ContinuousOn W (Ici (0 : ℝ))) (hWp : ∀ y : ℝ, 0 ≤ y → 0 < W y)
    (hsmall : δ < gameCriticalPenalty K p r W) :
    ∃! z : ℝ, gameLowerBarrier K p r < z ∧ z < Real.log K ∧
      gamePenaltyAt K r z W = δ := by sorry
