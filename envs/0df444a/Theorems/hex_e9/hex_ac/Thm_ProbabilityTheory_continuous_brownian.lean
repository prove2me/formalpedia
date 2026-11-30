-- Prove2me | Theorems.hex_e9.hex_ac.Thm_ProbabilityTheory_continuous_brownian
-- name    : ProbabilityTheory.continuous_brownian
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T05:38:10.326979+00:00
-- url     : https://prove2.me/theorems/e9ac8d58-52eb-4793-a72a-b975902f3786
-- title:
--   Continuity of canonical Brownian paths
-- statement:
--   Every path of canonical Brownian motion is continuous.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/BrownianMotion.lean#L440-L442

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

@[fun_prop]
theorem ProbabilityTheory.continuous_brownian (ω : ℝ≥0 → ℝ) : Continuous (brownian · ω) := by sorry
