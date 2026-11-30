-- Prove2me | Theorems.hex_f4.hex_8f.Thm_DirichletTransform_mul_regDirichletDensity_update_add_one
-- name    : DirichletTransform.mul_regDirichletDensity_update_add_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:09:14.375101+00:00
-- url     : https://prove2.me/theorems/f48ff3d6-0bd3-5a26-90d7-0d74fe4cc662
-- title:
--   Dirichlet Transform: mul reg Dirichlet Density update add one
-- statement:
--   Compatibility spelling for the density-shift lemma used by the earlier `R`-function
--   development.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/ParameterShift.lean#L93-L97
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/ParameterShift.lean#L93-L97

module
public import Definitions.hex_14.hex_4c.Def_Dirichlet_Complex
public import Definitions.hex_ed.hex_e4.Def_Dirichlet_ParameterShift
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.mul_regDirichletDensity_update_add_one {b : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) (i : ι) (u : ι → ℝ) :
    b i * regDirichletDensity (Function.update b i (b i + 1)) u =
      (u i : ℂ) * regDirichletDensity b u := by sorry
