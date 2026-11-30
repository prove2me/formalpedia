-- Prove2me | Theorems.hex_e4.hex_3b.Thm_lintegral_posSimplex_comp_aggregate
-- name    : lintegral_posSimplex_comp_aggregate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:03:37.875761+00:00
-- url     : https://prove2.me/theorems/e43b073a-29e5-408e-9529-0bdc93545da8
-- title:
--   lintegral pos Simplex comp aggregate: lintegral pos Simplex comp aggregate
-- statement:
--   Pushing Lebesgue measure on a solid simplex forward under coordinate aggregation
--   (`FunOnFinite.linearMap`) weights the target solid simplex by the product of fibre volumes.
--
--   This is the solid-simplex form of the aggregation identity used for `stdSimplexMeasure`.
--   The unique-target case is `lintegral_posSimplex_comp_sum`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/PositiveSimplex/Aggregation.lean#L339-L521
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/PositiveSimplex/Aggregation.lean#L339-L521

module
public import Definitions.hex_e2.hex_26.Def_StdSimplexMeasure_PositiveSimplex_SumIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.Finsupp.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Definitions.hex_f4.hex_92.Def_StdSimplexMeasure_ProdSlices
public import Definitions.hex_16.hex_81.Def_StdSimplexMeasure_PositiveSimplex_Aggregation
set_option autoImplicit true
@[expose] public section
open MeasureTheory
open scoped Classical
public section
noncomputable section

theorem lintegral_posSimplex_comp_aggregate
    {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β) (hf : Function.Surjective f) (r : ℝ) (hr : 0 ≤ r)
    (g : (β → ℝ) → ENNReal) (hg : Measurable g) :
    ∫⁻ x in posSimplex α r, g (FunOnFinite.linearMap ℝ ℝ f x) =
      ∫⁻ z in posSimplex β r, g z * posSimplexAggregateDensity f z := by sorry
