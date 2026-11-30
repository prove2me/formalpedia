-- Prove2me | Theorems.hex_e9.hex_36.Thm_MeasureTheory_Submartingale_predictablePart_nonneg_u0027__p2m_2fde1ec29b67
-- name    : MeasureTheory.Submartingale.predictablePart_nonneg_u0027__p2m_2fde1ec29b67
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T02:51:11.578363+00:00
-- url     : https://prove2.me/theorems/e936e2af-2706-5208-88f7-165245ecfce4
-- title:
--   Measure Theory Submartingale: predictable Part nonneg
-- statement:
--   The source theorem `MeasureTheory.Submartingale.predictablePart_nonneg'` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/DoobMeyer.lean#L295-L302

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

theorem MeasureTheory.Submartingale.predictablePart_nonneg_u0027__p2m_2fde1ec29b67 {ι Ω E : Type*} [LinearOrder ι]
    [LocallyFiniteOrder ι] [OrderBot ι] [SuccOrder ι] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [PartialOrder E]
    [IsOrderedAddMonoid E] {S : ι → Ω → E} {𝓕 : Filtration ι mΩ} (hs : Submartingale S 𝓕 P) :
    ∀ᵐ ω ∂P, ∀ n, 0 ≤ _root_.predictablePart S 𝓕 P n ω := by sorry
