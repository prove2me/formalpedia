-- Prove2me | Theorems.hex_de.hex_6c.Thm_ProbabilityTheory_uniformContinuousOn_of_mem_holderSet
-- name    : ProbabilityTheory.uniformContinuousOn_of_mem_holderSet
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:12:53.417362+00:00
-- url     : https://prove2.me/theorems/de6c9f43-4055-46f7-b457-53172b0af5b5
-- title:
--   Probability Theory: uniform Continuous On of mem holder Set
-- statement:
--   The source theorem `ProbabilityTheory.uniformContinuousOn_of_mem_holderSet` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/KolmogorovChentsov.lean#L357-L362

import Definitions.hex_10.hex_4d.Def_BrownianMotion_Continuity_KolmogorovChentsov_F000_BM8fd8dc52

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

section aux

end aux

open ProbabilityTheory

variable {T Ω E : Type*} {mΩ : MeasurableSpace Ω}
  {X : T → Ω → E} {c : ℝ≥0∞} {d p q : ℝ} {M β : ℝ≥0} {P : Measure Ω}
  {U : Set T}



variable [PseudoEMetricSpace T] [PseudoEMetricSpace E]

theorem ProbabilityTheory.uniformContinuousOn_of_mem_holderSet
    (hT : HasCoveringExponent U c d)
    (hp_pos : 0 < p) (hβ_pos : 0 < β)
    {T' : Set T} {ω : Ω} (hω : ω ∈ holderSet X T' p β U) :
    UniformContinuousOn (fun (t : T') ↦ X t ω) {x : T' | ↑x ∈ U} := by sorry
