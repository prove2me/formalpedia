-- Prove2me | Theorems.hex_e8.hex_61.Thm_ProbabilityTheory_IsPreBrownianReal_isMartingale
-- name    : ProbabilityTheory.IsPreBrownianReal.isMartingale
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:19:04.608555+00:00
-- url     : https://prove2.me/theorems/e8618d84-f6b9-50c9-bd5b-7a2fe6621221
-- title:
--   Probability Theory Is Pre Brownian Real: is Martingale
-- statement:
--   The source theorem `ProbabilityTheory.IsPreBrownianReal.isMartingale` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/BrownianMotion.lean#L169-L187

import Definitions.hex_19.hex_87.Def_BrownianMotion_Gaussian_BrownianMotion_F001_BM8fd8dc52

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Brownian motion

-/


open MeasureTheory NNReal WithLp Finset MeasurableSpace Filtration Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction

variable {T Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

open ProbabilityTheory



variable (X : ℝ≥0 → Ω → ℝ)

variable {X} {P : Measure Ω}

theorem ProbabilityTheory.IsPreBrownianReal.isMartingale (X : ℝ≥0 → Ω → ℝ) (𝓕 : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    [IsProbabilityMeasure P] [hX : IsFilteredPreBrownian X 𝓕 P] : Martingale X 𝓕 P := by sorry
