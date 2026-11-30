-- Prove2me | Theorems.hex_ed.hex_5f.Thm_DirichletTransform_regCarlsonRSlit_eq_addDirichletUnit
-- name    : DirichletTransform.regCarlsonRSlit_eq_addDirichletUnit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:21:59.283422+00:00
-- url     : https://prove2.me/theorems/ed5f3807-f3af-5efe-8262-47ec9702bdec
-- title:
--   Dirichlet Transform: reg Carlson RSlit eq add Dirichlet Unit
-- statement:
--   The parameter-raising identity on the full slit domain, without dividing by
--   the exponent or total parameter.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitRelations.lean#L18-L34
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitRelations.lean#L18-L34

module
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
public import Definitions.hex_f9.hex_17.Def_Carlson_R_SlitRelations
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regCarlsonRSlit_eq_addDirichletUnit (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRSlitDomain) (i : ι) :
    regCarlsonRSlit t b z =
      ((∑ j, b j) + t) * regCarlsonRSlit t (addDirichletUnit b i) z -
        t * z i * regCarlsonRSlit (t - 1) (addDirichletUnit b i) z := by sorry
