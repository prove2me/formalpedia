-- Prove2me | Theorems.hex_e0.hex_40.Thm_analyticOnNhd_integral_mul_compact_kernel
-- name    : analyticOnNhd_integral_mul_compact_kernel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:07:20.558351+00:00
-- url     : https://prove2.me/theorems/e040aae5-ab0c-4eed-b2fe-5de88f19d753
-- title:
--   analytic On Nhd integral mul compact kernel: analytic On Nhd integral mul compact kernel
-- statement:
--   Holomorphic dependence of a compact weighted integral of a jointly
--   holomorphic kernel. Only the parametrization, not the weight, must be continuous.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/ContourIntegral.lean#L28-L71
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/SeveralComplexVariables/ContourIntegral.lean#L28-L71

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

theorem analyticOnNhd_integral_mul_compact_kernel
    {μ : Measure α} {K : Set α} (hK : IsCompact K)
    {g : α → ℂ} (hg : IntegrableOn g K μ)
    {γ : α → ℂ} (hγ : ContinuousOn γ K)
    {U : Set E} (hU : IsOpen U) {W : Set (E × ℂ)}
    {H : E × ℂ → ℂ} (hH : AnalyticOnNhd ℂ H W)
    (hW : ∀ x ∈ U, ∀ t ∈ K, (x, γ t) ∈ W) :
    AnalyticOnNhd ℂ (fun x => ∫ t in K, g t * H (x, γ t) ∂μ) U := by sorry
