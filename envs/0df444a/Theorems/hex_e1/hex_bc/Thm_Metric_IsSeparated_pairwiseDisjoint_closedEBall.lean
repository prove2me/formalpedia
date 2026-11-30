-- Prove2me | Theorems.hex_e1.hex_bc.Thm_Metric_IsSeparated_pairwiseDisjoint_closedEBall
-- name    : Metric.IsSeparated.pairwiseDisjoint_closedEBall
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:09:04.343081+00:00
-- url     : https://prove2.me/theorems/e1bc541a-6f73-4c33-a608-e1dbc9ecbdf4
-- title:
--   Metric Is Separated: pairwise Disjoint closed EBall
-- statement:
--   The source theorem `Metric.IsSeparated.pairwiseDisjoint_closedEBall` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Metric.lean#L23-L32

import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Order.CompletePartialOrder
import Mathlib.Topology.MetricSpace.MetricSeparated



open ENNReal NNReal

theorem Metric.IsSeparated.pairwiseDisjoint_closedEBall {E : Type*} [PseudoEMetricSpace E]
    {s : Set E} {ε : ℝ≥0∞} (hs : IsSeparated ε s) :
    s.PairwiseDisjoint (Metric.closedEBall · (ε / 2)) := by sorry
