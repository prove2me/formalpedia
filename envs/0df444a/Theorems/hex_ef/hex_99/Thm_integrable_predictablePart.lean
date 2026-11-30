-- Prove2me | Theorems.hex_ef.hex_99.Thm_integrable_predictablePart
-- name    : integrable_predictablePart
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:36:44.371632+00:00
-- url     : https://prove2.me/theorems/ef99ad51-f869-468d-9114-e031b095aa94
-- title:
--   integrable predictable Part
-- statement:
--   The source theorem `integrable_predictablePart` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/DoobMeyer.lean#L273-L280

import Definitions.hex_ef.hex_b4.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F005

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Doob-Meyer decomposition theorem

-/


open MeasureTheory Filter Order ProbabilityTheory Convexity
open scoped NNReal ENNReal Topology

section DenseMesh

end DenseMesh

theorem integrable_predictablePart {ι Ω E : Type*} [Preorder ι] [LocallyFiniteOrderBot ι]
    [SuccOrder ι] {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (S : ι → Ω → E) (𝓕 : Filtration ι mΩ) (P : Measure Ω)
    (t : ι) :
    Integrable (predictablePart S 𝓕 P t) P := by sorry
