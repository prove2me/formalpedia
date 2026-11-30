-- Prove2me | Theorems.hex_fa.hex_7f.Thm_BramsonQueueing_FIFOKelly_FluidLimit_fifo_associated
-- name    : BramsonQueueing.FIFOKelly.FluidLimit.fifo_associated
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T23:47:15.598775+00:00
-- url     : https://prove2.me/theorems/fa7f95e5-aa77-5da6-a06b-d1771efb1373
-- title:
--   The FIFO fluid model is associated with FIFO networks
-- statement:
--   For an HL queueing network whose sample paths satisfy the pathwise queueing network equations and the FIFO equation (5.18) on the good set, the FIFO fluid model is associated with the network: for every good $\omega$ and every admissible scaling sequence $(a_n,x_n)$ (as in (4.71)), some subsequence of the scaled processes $X^{x_n}(a_n t)/a_n$ converges uniformly on compact time sets to a solution of the basic fluid model equations (4.50)–(4.55) together with the FIFO fluid equation (5.18); and every fluid limit of the network is such a solution.
--
--   This combines Proposition 4.12 with the observation in §5.3 that (5.18) passes to fluid limits.
-- source:
--   Bramson, Stability of Queueing Networks, LNM 1950 (2008), Proposition 4.12, printed p. 113 (PDF 121), and §5.3 discussion after (5.19), printed p. 147 (PDF 155)

import Definitions.hex_72.hex_d7.Def_BramsonQueueing_FIFOKelly_QNEq

namespace BramsonQueueing.FIFOKelly

open MeasureTheory Set Filter
open scoped BigOperators ENNReal NNReal

theorem FluidLimit.fifo_associated {K J : ℕ} {S Ω : Type} [MetricSpace S]
    [MeasurableSpace S] [BorelSpace S] [LocallyCompactSpace S]
    [TopologicalSpace.SeparableSpace S] [MeasurableSpace Ω] (N : HLNetwork K J S Ω)
    (hQ : ∀ ω, GoodPrimitives N.parameters N.primitives ω → ∀ x : S, QNEquations N x ω)
    (hF : ∀ ω, GoodPrimitives N.parameters N.primitives ω → ∀ x : S,
      FIFO N.parameters (networkPaths N x ω)) :
    Associated N (fifoModel N.parameters) := by sorry

end BramsonQueueing.FIFOKelly
