-- Prove2me | Theorems.hex_f0.hex_65.Thm_MeasureTheory_setIntegral_prod_slices
-- name    : MeasureTheory.setIntegral_prod_slices
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T01:59:41.059639+00:00
-- url     : https://prove2.me/theorems/f065d72d-c8e5-420d-af52-247e92589359
-- title:
--   Measure Theory: set Integral prod slices
-- statement:
--   Fubini's theorem for an integrable function restricted to a measurable subset `T` of a
--   product. The inner integral is over the section `{y | (x, y) ∈ T}`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/ProdSlices.lean#L96-L110
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/StdSimplexMeasure/ProdSlices.lean#L96-L110

module
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Definitions.hex_f4.hex_92.Def_StdSimplexMeasure_ProdSlices
set_option autoImplicit true
@[expose] public section
open MeasureTheory Set
public section
noncomputable section
open MeasureTheory

theorem MeasureTheory.setIntegral_prod_slices
    {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]
    (T : Set (α × β)) (hT : MeasurableSet T)
    (f : α × β → E) (hf : IntegrableOn f T (μ.prod ν)) :
    ∫ p in T, f p ∂μ.prod ν =
      ∫ x, ∫ y in Prod.mk x ⁻¹' T, f (x, y) ∂ν ∂μ := by sorry
