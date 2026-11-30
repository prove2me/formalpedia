-- Prove2me | Theorems.hex_ff.hex_0d.Thm_weights_sum_mem_convexTail
-- name    : weights_sum_mem_convexTail
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T05:09:04.892285+00:00
-- url     : https://prove2.me/theorems/ff0d4b64-0c8b-59ee-b0a1-8208212be67d
-- title:
--   weights sum mem convex Tail
-- statement:
--   The source theorem `weights_sum_mem_convexTail` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Komlos.lean#L160-L170

import Definitions.hex_36.hex_cf.Def_BrownianMotion_StochasticIntegral_Komlos_F000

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


variable [AddCommGroup E] [Module ℝ E]

theorem weights_sum_mem_convexTail {x y : ℕ → E} (hy : y ∈ convexTail x) {w : ℕ → StdSimplex ℝ ℕ}
    (hw : ∀ n, ∀ m < n, (w n).weights m = 0) :
    (fun n ↦ (w n).weights.sum fun m r ↦ r • y m) ∈ convexTail x := by sorry
