-- Prove2me | Theorems.hex_dc.hex_a4.Thm_Metric_nonempty_closedEBall
-- name    : Metric.nonempty_closedEBall
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:10:53.841676+00:00
-- url     : https://prove2.me/theorems/dca4bb0d-f69d-5cdf-a592-2a360770a673
-- title:
--   Metric: nonempty closed EBall
-- statement:
--   The source theorem `Metric.nonempty_closedEBall` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Metric.lean#L34-L36

import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Order.CompletePartialOrder
import Mathlib.Topology.MetricSpace.MetricSeparated



open ENNReal NNReal

@[simp]
theorem Metric.nonempty_closedEBall {E : Type*} [PseudoEMetricSpace E] {x : E} {r : ℝ≥0∞} :
    (closedEBall x r).Nonempty := by sorry
