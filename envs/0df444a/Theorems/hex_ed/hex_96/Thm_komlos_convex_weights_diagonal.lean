-- Prove2me | Theorems.hex_ed.hex_96.Thm_komlos_convex_weights_diagonal
-- name    : komlos_convex_weights_diagonal
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:37:10.892208+00:00
-- url     : https://prove2.me/theorems/ed962646-300e-47e0-b189-fb944cce1f36
-- title:
--   komlos convex weights diagonal
-- statement:
--   The source theorem `komlos_convex_weights_diagonal` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Komlos.lean#L404-L412

import Definitions.hex_e5.hex_81.Def_BrownianMotion_StochasticIntegral_ConvexWeights_F000
import Definitions.hex_4c.hex_ee.Def_BrownianMotion_StochasticIntegral_ConvexWeights_F001
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.Probability.Moments.Basic
import Mathlib.Topology.UniformSpace.Cauchy

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Jonas Bayer
-/

/-!
# Komlos lemmas

-/


variable {E Ω : Type*} {mΩ : MeasurableSpace Ω}

open Filter MeasureTheory Convexity
open scoped Topology NNReal ENNReal

section Module
variable [AddCommGroup E] [Module ℝ E]

end Module


variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [CompleteSpace E]

open StdSimplex

theorem komlos_convex_weights_diagonal {x : ℕ → ℕ → E} (hx : ∀ i : ℕ, ∃ M : ℝ, ∀ n, ‖x i n‖ ≤ M) :
    ∃ (η : ℕ → StdSimplex ℝ ℕ), (∀ n, ∀ m < n, (η n).weights m = 0) ∧ ∀ i : ℕ,
    ∃ glim : E, Tendsto (fun n ↦ (η n).weights.sum (fun m ηm ↦ ηm • x i m)) atTop (𝓝 glim) := by sorry
