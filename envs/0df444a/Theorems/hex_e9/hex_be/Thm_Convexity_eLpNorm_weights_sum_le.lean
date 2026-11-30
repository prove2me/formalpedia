-- Prove2me | Theorems.hex_e9.hex_be.Thm_Convexity_eLpNorm_weights_sum_le
-- name    : Convexity.eLpNorm_weights_sum_le
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:15:04.380453+00:00
-- url     : https://prove2.me/theorems/e9be6040-6568-5d84-9394-6f628b097aee
-- title:
--   Convexity: e Lp Norm weights sum le
-- statement:
--   The source theorem `Convexity.eLpNorm_weights_sum_le` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/ConvexWeights.lean#L65-L80

import Definitions.hex_4c.hex_ee.Def_BrownianMotion_StochasticIntegral_ConvexWeights_F001


/-
# Lemmas on StdSimplex
-/


variable {R : Type*} [PartialOrder R] [Semiring R] [IsStrictOrderedRing R] {M N P : Type*}

open Convexity

open StdSimplex

open MeasureTheory
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Type*} [MeasurableSpace Ω]

theorem Convexity.eLpNorm_weights_sum_le {μ : Measure Ω} (w : StdSimplex ℝ ℕ)
    {h : ℕ → Ω → E} {B : ℝ≥0∞}
    (hB : ∀ m, sourceELpNorm (h m) 1 μ ≤ B) :
    sourceELpNorm (w.weights.sum fun m c ↦ c • h m) 1 μ ≤ B := by sorry
