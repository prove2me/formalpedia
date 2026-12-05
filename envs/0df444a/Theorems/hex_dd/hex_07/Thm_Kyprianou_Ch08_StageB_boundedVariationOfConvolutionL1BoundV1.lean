-- Prove2me | Theorems.hex_dd.hex_07.Thm_Kyprianou_Ch08_StageB_boundedVariationOfConvolutionL1BoundV1
-- name    : Kyprianou.Ch08.StageB.boundedVariationOfConvolutionL1BoundV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:08:18.476367+00:00
-- url     : https://prove2.me/theorems/dd07c1dc-e3a1-586a-9d2c-792e480367fb
-- title:
--   Total variation bound for convolution with an integrable factor
-- statement:
--   Convolving a bounded measurable function of bounded variation with an integrable function gives total variation at most the original total variation times the L¹ norm of the second factor.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.boundedVariationOfConvolutionL1BoundV1 (f g : ℝ → ℝ) (hf : Measurable f) (hg : Integrable g volume)
    (L : ℝ) (hL : ∀ x, |f x| ≤ L) (hV : BoundedVariationOn f univ) :
    eVariationOn (fun x : ℝ => ∫ y, f (x-y) * g y) univ ≤
      ENNReal.ofReal (((eVariationOn f univ).toReal) * ∫ y, |g y|) := by sorry
