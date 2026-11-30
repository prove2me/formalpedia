-- Prove2me | Theorems.hex_e3.hex_53.Thm_DirichletTransform_analyticOnNhd_shiftedComplexKernelIntegral
-- name    : DirichletTransform.analyticOnNhd_shiftedComplexKernelIntegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:15:09.386048+00:00
-- url     : https://prove2.me/theorems/e353990a-61c9-5b1f-bc39-af56786e8920
-- title:
--   Dirichlet Transform: analytic On Nhd shifted Complex Kernel Integral
-- statement:
--   Every finite shift expression is jointly holomorphic on its convergence region.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Transform/Parametric.lean#L85-L107
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Transform/Parametric.lean#L85-L107

module
public import Definitions.hex_d1.hex_b5.Def_Dirichlet_Transform
public import Definitions.hex_7a.hex_3b.Def_Dirichlet_Complex_Parametric
public import Definitions.hex_61.hex_b8.Def_Dirichlet_Transform_Parametric
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory MeasureTheory.Measure ProbabilityTheory Set Filter Metric
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem DirichletTransform.analyticOnNhd_shiftedComplexKernelIntegral
    {U : Set (κ → ℂ)} (hU : IsOpen U) {W : Set ((κ → ℂ) × (ι → ℂ))}
    {H : ((κ → ℂ) × (ι → ℂ)) → ℂ} (hH : AnalyticOnNhd ℂ H W)
    (hW : ∀ z ∈ U, ∀ u ∈ Convexity.StdSimplex.coordinateSet ℝ ι,
      (z, fun i => (u i : ℂ)) ∈ W) (i : ι) (l : List {j : ι // j ≠ i}) :
    AnalyticOnNhd ℂ (shiftedComplexKernelIntegral i l H) (shiftRegion i l ×ˢ U) := by sorry
