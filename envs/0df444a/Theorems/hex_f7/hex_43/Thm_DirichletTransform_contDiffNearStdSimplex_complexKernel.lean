-- Prove2me | Theorems.hex_f7.hex_43.Thm_DirichletTransform_contDiffNearStdSimplex_complexKernel
-- name    : DirichletTransform.contDiffNearStdSimplex_complexKernel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:02:29.604459+00:00
-- url     : https://prove2.me/theorems/f743780b-833c-5e37-a1c0-cdf7a8d2e2ca
-- title:
--   Dirichlet Transform: cont Diff Near Std Simplex complex Kernel
-- statement:
--   Restriction of a holomorphic kernel is smooth near the real simplex.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Transform/Parametric.lean#L38-L48
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Transform/Parametric.lean#L38-L48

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

theorem DirichletTransform.contDiffNearStdSimplex_complexKernel
    {W : Set ((κ → ℂ) × (ι → ℂ))} (hWo : IsOpen W)
    {H : ((κ → ℂ) × (ι → ℂ)) → ℂ} (hH : AnalyticOnNhd ℂ H W)
    (z : κ → ℂ) (hW : ∀ u ∈ Convexity.StdSimplex.coordinateSet ℝ ι,
      (z, fun i => (u i : ℂ)) ∈ W) (N : ℕ) :
    ContDiffNearStdSimplex N (fun u => H (z, fun i => (u i : ℂ))) := by sorry
