-- Prove2me | Theorems.hex_f7.hex_00.Thm_AdaptiveRefresh_Main_Reduction_expanderLoop_chooseBudget
-- name    : AdaptiveRefresh.Main.Reduction.expanderLoop_chooseBudget
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-13T00:02:12.111933+00:00
-- url     : https://prove2.me/theorems/f700c297-4f21-51d3-8ee1-61ea612b61e1
-- title:
--   A common resource budget for all runs of the expander coordinator
-- statement:
--   Fix the polynomial exponents, the phase accuracy scale, the sampler strength, and the confidence. One set of positive resource bounds works at every input size. It pays for initialization and provides the common rates that the checkpoint proofs use to charge child steps and phase replacements.
-- source:
--   https://arxiv.org/pdf/2612.15095#page=7

import Definitions.hex_8f.hex_da.Def_AdaptiveRefresh_Main_ExpanderLoopState
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction VehicleRoutingSurvey.Routing

theorem AdaptiveRefresh.Main.Reduction.expanderLoop_chooseBudget (D q K : ℕ) (confidence : ℝ) (hD : 0 < D) :
    ∃ B : ResourceBounds, PositiveBounds B ∧
      ∀ x : ExpanderLoopInput, x.D = D → x.q = q → x.strength = K → x.confidence = confidence →
        x.budget = B → (0 < x.eps) → x.eps < 1/2 → x.graph.length ≤ x.m →
        x.eta = phaseAccuracy D q (2 + ((max 2 x.m).log2 : ℝ)) x.eps →
        ∃ rates : ExpanderLoopRates x,
          let boot := 10 + (64 + 8 * x.bits + 26 * x.graph.length +
            (16 + ((expanderAccuracyForBootCode D q).length + (5*x.bits+10)))) + 11
          (boot : ℝ) + rates.init * ((x.n + x.graph.length + 1 : ℕ) : ℝ) ≤
            initBudget B x.n x.m x.eps := by sorry
