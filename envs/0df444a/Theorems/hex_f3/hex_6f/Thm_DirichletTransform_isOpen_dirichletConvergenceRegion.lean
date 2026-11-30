-- Prove2me | Theorems.hex_f3.hex_6f.Thm_DirichletTransform_isOpen_dirichletConvergenceRegion
-- name    : DirichletTransform.isOpen_dirichletConvergenceRegion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:51:18.63449+00:00
-- url     : https://prove2.me/theorems/f36f0f43-942f-5f60-a97b-eae82045def9
-- title:
--   Dirichlet Transform: is Open dirichlet Convergence Region
-- statement:
--   Dirichlet convergence regions are open.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Transform.lean#L61-L69
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Transform.lean#L61-L69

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

theorem DirichletTransform.isOpen_dirichletConvergenceRegion (N : ℕ) :
    IsOpen (dirichletConvergenceRegion (ι := ι) N) := by sorry
