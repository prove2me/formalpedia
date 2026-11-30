-- Prove2me | Theorems.hex_e3.hex_76.Thm_ProbabilityTheory_measurable_brownian_uncurry
-- name    : ProbabilityTheory.measurable_brownian_uncurry
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T05:38:57.842186+00:00
-- url     : https://prove2.me/theorems/e376e34a-7023-4989-badb-867de457bf99
-- title:
--   Joint measurability of Brownian motion
-- statement:
--   The uncurried map from time and outcome to canonical Brownian motion is measurable.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/BrownianMotion.lean#L467-L468

import Definitions.hex_9e.hex_3a.Def_BrownianMotion_Gaussian_BrownianMotion_F003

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

section IsPreBrownianReal

variable (X : ℝ≥0 → Ω → ℝ)

variable {X} {P : Measure Ω}

end IsPreBrownianReal

section IsBrownianReal

variable (X : ℝ≥0 → Ω → ℝ)

variable {X}

end IsBrownianReal

-- for blueprint

-- for blueprint

theorem ProbabilityTheory.measurable_brownian_uncurry : Measurable brownian.uncurry := by sorry
