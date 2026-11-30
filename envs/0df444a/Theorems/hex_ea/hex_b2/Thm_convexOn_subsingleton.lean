-- Prove2me | Theorems.hex_ea.hex_b2.Thm_convexOn_subsingleton
-- name    : convexOn_subsingleton
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T04:27:23.925977+00:00
-- url     : https://prove2.me/theorems/eab2611a-f4f5-43f8-8c7d-fb98d0b000d2
-- title:
--   convex On subsingleton
-- statement:
--   The source theorem `convexOn_subsingleton` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Analysis.lean#L14-L22

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm



open MeasureTheory
open scoped ENNReal NNReal

attribute [simp] convex_empty
attribute [simp] convex_univ

@[nontriviality]
theorem convexOn_subsingleton {𝕜 E β : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid E]
    [Subsingleton E] [AddCommMonoid β] [PartialOrder β] [SMul 𝕜 E] [Module 𝕜 β] (s : Set E)
    (f : E → β) : ConvexOn 𝕜 s f := by sorry
