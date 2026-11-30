-- Prove2me | Theorems.hex_e0.hex_39.Thm_martingale_martingalePart_mesh
-- name    : martingale_martingalePart_mesh
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:41:06.570705+00:00
-- url     : https://prove2.me/theorems/e039a9ab-8267-5495-a4ee-7c3b7bbe73c1
-- title:
--   martingale martingale Part mesh
-- statement:
--   The source theorem `martingale_martingalePart_mesh` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/DoobMeyer.lean#L461-L469

import Definitions.hex_cf.hex_0e.Def_BrownianMotion_StochasticIntegral_DoobMeyer_F006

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

theorem martingale_martingalePart_mesh {ι Ω E : Type*} [TopologicalSpace ι]
    [SecondCountableTopology ι] [LinearOrder ι] [OrderBot ι] [OrderTop ι] [OrderTopology ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {S : ι → Ω → E} {𝓕 : Filtration ι mΩ} [SigmaFiniteFiltration P 𝓕]
    (hS_adapted : StronglyAdapted 𝓕 S) (hS_int : ∀ t, Integrable (S t) P) (n : ℕ) :
    Martingale (martingalePart (S ∘ Subtype.val) (meshFiltration 𝓕 n) P) (meshFiltration 𝓕 n) P := by sorry
