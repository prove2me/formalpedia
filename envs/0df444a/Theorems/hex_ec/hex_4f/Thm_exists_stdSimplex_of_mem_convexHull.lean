-- Prove2me | Theorems.hex_ec.hex_4f.Thm_exists_stdSimplex_of_mem_convexHull
-- name    : exists_stdSimplex_of_mem_convexHull
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:36:09.372326+00:00
-- url     : https://prove2.me/theorems/ec4fd592-3c7b-4dbc-bb13-71a65273289a
-- title:
--   exists std Simplex of mem convex Hull
-- statement:
--   The source theorem `exists_stdSimplex_of_mem_convexHull` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Komlos.lean#L125-L145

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

theorem exists_stdSimplex_of_mem_convexHull {M ι : Type*} [AddCommGroup E] [Field M] [LinearOrder M]
    [IsStrictOrderedRing M] [Module M E] {s : ι → E} {x : E}
    (hx : x ∈ convexHull M (Set.range s)) :
    ∃ (w : StdSimplex M ι), x = w.weights.sum (fun i wi ↦ wi • s i) := by sorry
