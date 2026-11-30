-- Prove2me | Theorems.hex_f7.hex_9b.Thm_measure_add_ge_le_add_measure_ge
-- name    : measure_add_ge_le_add_measure_ge
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:41:01.444041+00:00
-- url     : https://prove2.me/theorems/f79b7b1b-35b8-5ff2-8f7a-026fa2248fd5
-- title:
--   measure add ge le add measure ge
-- statement:
--   The source theorem `measure_add_ge_le_add_measure_ge` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/KolmogorovChentsovInequality.lean#L43-L57

import Definitions.hex_a7.hex_db.Def_BrownianMotion_Continuity_IsKolmogorovProcess_F000_BM8fd8dc52
import Mathlib.Data.Set.FiniteExhaustion

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Kolmogorov-Chentsov theorem

-/


open MeasureTheory Filter
open Metric (HasCoveringExponent)
open scoped ENNReal NNReal Topology Asymptotics

theorem measure_add_ge_le_add_measure_ge {Ω : Type*} {_ : MeasurableSpace Ω} {P : Measure Ω}
    {f g : Ω → ℝ≥0∞} {x u : ℝ≥0∞} (hu : u ≤ x) :
    P {ω | x ≤ f ω + g ω} ≤ P {ω | u ≤ f ω} + P {ω | x - u ≤ g ω} := by sorry
