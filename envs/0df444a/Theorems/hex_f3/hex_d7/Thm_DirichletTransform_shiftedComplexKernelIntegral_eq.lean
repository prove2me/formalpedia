-- Prove2me | Theorems.hex_f3.hex_d7.Thm_DirichletTransform_shiftedComplexKernelIntegral_eq
-- name    : DirichletTransform.shiftedComplexKernelIntegral_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:17:06.268196+00:00
-- url     : https://prove2.me/theorems/f3d7f52f-319a-581b-828a-8daa138eede6
-- title:
--   Dirichlet Transform: shifted Complex Kernel Integral eq
-- statement:
--   The finite shift expression agrees with the native integral sufficiently far inside
--   the convergence region. This is the integration-by-parts identification used for gluing.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Transform/Parametric.lean#L111-L161
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Transform/Parametric.lean#L111-L161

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

theorem DirichletTransform.shiftedComplexKernelIntegral_eq
    {W : Set ((κ → ℂ) × (ι → ℂ))} (hWo : IsOpen W)
    {H : ((κ → ℂ) × (ι → ℂ)) → ℂ} (hH : AnalyticOnNhd ℂ H W)
    (z : κ → ℂ) (hW : ∀ u ∈ Convexity.StdSimplex.coordinateSet ℝ ι,
      (z, fun i => (u i : ℂ)) ∈ W) (i : ι) (l : List {j : ι // j ≠ i})
    {b : ι → ℂ} (hb : ∀ k, (l.length : ℝ) + 2 < (b k).re) :
    shiftedComplexKernelIntegral i l H (b, z) =
      regDirichletIntegral b (fun u => H (z, fun k => (u k : ℂ))) := by sorry
