-- Prove2me | Theorems.hex_f6.hex_3a.Thm_analyticOnNhd_circleIntegral_kernel_mul
-- name    : analyticOnNhd_circleIntegral_kernel_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:07:29.947355+00:00
-- url     : https://prove2.me/theorems/f63a7ff0-6c67-50ae-b722-8b9b8d1b26bd
-- title:
--   analytic On Nhd circle Integral kernel mul: analytic On Nhd circle Integral kernel mul
-- statement:
--   Integrating a holomorphic parameter-dependent kernel against a continuous
--   boundary function on a fixed circle preserves holomorphy in all parameters.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/ContourIntegral.lean#L76-L94
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/ContourIntegral.lean#L76-L94

module
public import Definitions.hex_e7.hex_e3.Def_SeveralComplexVariables_ParametricIntegral
public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Definitions.hex_00.hex_be.Def_SeveralComplexVariables_ContourIntegral
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory Filter Metric Set
open scoped Topology
public section
variable {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [MeasurableSpace α] [TopologicalSpace α]
  [BorelSpace α] [T2Space α]
omit [MeasurableSpace α] [TopologicalSpace α] [BorelSpace α] [T2Space α]

theorem analyticOnNhd_circleIntegral_kernel_mul
    {U : Set E} (hU : IsOpen U) {W : Set (E × ℂ)}
    {H : E × ℂ → ℂ} (hH : AnalyticOnNhd ℂ H W)
    {c : ℂ} {R : ℝ} (hR : 0 ≤ R) {f : ℂ → ℂ}
    (hf : ContinuousOn f (sphere c R))
    (hW : ∀ x ∈ U, ∀ s ∈ sphere c R, (x, s) ∈ W) :
    AnalyticOnNhd ℂ (fun x => ∮ s in C(c, R), H (x, s) * f s) U := by sorry
