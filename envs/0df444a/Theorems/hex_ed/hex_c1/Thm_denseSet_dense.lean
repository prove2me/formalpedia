-- Prove2me | Theorems.hex_ed.hex_c1.Thm_denseSet_dense
-- name    : denseSet_dense
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:31:18.79454+00:00
-- url     : https://prove2.me/theorems/edc10134-470a-4d1b-85e9-d3c004538cd9
-- title:
--   dense Set dense
-- statement:
--   The source theorem `denseSet_dense` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/DoobMeyer.lean#L108-L110

import Definitions.hex_20.hex_a2.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F001

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Doob-Meyer decomposition theorem

-/


open MeasureTheory Filter Order ProbabilityTheory Convexity
open scoped NNReal ENNReal Topology

theorem denseSet_dense (ι : Type*) [Preorder ι] [OrderBot ι] [OrderTop ι]
    [TopologicalSpace ι] [SecondCountableTopology ι] : Dense (denseSet ι) := by sorry
