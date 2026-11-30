-- Prove2me | Theorems.hex_f2.hex_30.Thm_DirichletTransform_mvBetaConvergent_subset_dirichletConvergenceRegion
-- name    : DirichletTransform.mvBetaConvergent_subset_dirichletConvergenceRegion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:57:41.135114+00:00
-- url     : https://prove2.me/theorems/f230a0a7-422c-5646-9bfc-a7dfe12d05d7
-- title:
--   Dirichlet Transform: mv Beta Convergent subset dirichlet Convergence Region
-- statement:
--   The ordinary convergence region is contained in every finite-order continuation region.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Transform.lean#L87-L90
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Transform.lean#L87-L90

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
omit [Fintype ι]

theorem DirichletTransform.mvBetaConvergent_subset_dirichletConvergenceRegion (N : ℕ) :
    mvBetaConvergent ⊆ dirichletConvergenceRegion (ι := ι) N := by sorry
