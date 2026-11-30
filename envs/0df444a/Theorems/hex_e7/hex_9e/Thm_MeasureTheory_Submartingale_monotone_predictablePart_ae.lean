-- Prove2me | Theorems.hex_e7.hex_9e.Thm_MeasureTheory_Submartingale_monotone_predictablePart_ae
-- name    : MeasureTheory.Submartingale.monotone_predictablePart_ae
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:51:46.486894+00:00
-- url     : https://prove2.me/theorems/e79e2068-c2f1-4c6e-8f30-6024f50e6cbe
-- title:
--   Measure Theory Submartingale: monotone predictable Part ae
-- statement:
--   The source theorem `MeasureTheory.Submartingale.monotone_predictablePart_ae` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/DoobMeyer.lean#L282-L293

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

theorem MeasureTheory.Submartingale.monotone_predictablePart_ae {ι Ω E : Type*} [LinearOrder ι]
    [LocallyFiniteOrderBot ι] [SuccOrder ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [PartialOrder E]
    [IsOrderedAddMonoid E] {S : ι → Ω → E} {𝓕 : Filtration ι mΩ} (hs : Submartingale S 𝓕 P) :
    ∀ᵐ ω ∂P, Monotone (_root_.predictablePart S 𝓕 P · ω) := by sorry
