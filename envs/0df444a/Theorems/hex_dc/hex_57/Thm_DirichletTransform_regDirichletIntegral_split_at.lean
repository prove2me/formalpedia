-- Prove2me | Theorems.hex_dc.hex_57.Thm_DirichletTransform_regDirichletIntegral_split_at
-- name    : DirichletTransform.regDirichletIntegral_split_at
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:08:32.926898+00:00
-- url     : https://prove2.me/theorems/dc57231f-6e00-5c1a-b367-47e770b4dd4b
-- title:
--   Dirichlet Transform: reg Dirichlet Integral split at
-- statement:
--   Native slice formula: a regularized Dirichlet integral is an incomplete Mellin transform
--   in one coordinate of a complementary regularized Dirichlet integral on the opposite face.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Transform.lean#L211-L303
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Transform.lean#L211-L303

module
public import Definitions.hex_08.hex_26.Def_Dirichlet_Complex_Analytic
public import Definitions.hex_c9.hex_d0.Def_Dirichlet_Polynomial
public import Definitions.hex_c8.hex_6e.Def_StdSimplexMeasure_Smooth
public import Definitions.hex_26.hex_88.Def_Dirichlet_IntegrationByParts
public import Definitions.hex_43.hex_cd.Def_Pochhammer_IncompleteMellin
public import Mathlib.Analysis.Analytic.Uniqueness
public import Definitions.hex_d1.hex_b5.Def_Dirichlet_Transform
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory MeasureTheory.Measure Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regDirichletIntegral_split_at [Nontrivial ι] (i : ι)
    {b : ι → ℂ} (hb : b ∈ mvBetaConvergent)
    {f : (ι → ℝ) → ℂ} (hf : ContinuousOn f (Convexity.StdSimplex.coordinateSet ℝ ι)) :
    regDirichletIntegral b f =
      regIncompleteMellin (b i) 1 (fun t =>
        (1 - (t : ℂ)) ^ (∑ q : {j : ι // j ≠ i}, b q - 1) *
          regDirichletIntegral (fun q : {j : ι // j ≠ i} => b q)
            (stdSimplexSlice i t f)) := by sorry
