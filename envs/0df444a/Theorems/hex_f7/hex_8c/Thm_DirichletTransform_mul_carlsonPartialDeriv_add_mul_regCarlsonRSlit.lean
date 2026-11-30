-- Prove2me | Theorems.hex_f7.hex_8c.Thm_DirichletTransform_mul_carlsonPartialDeriv_add_mul_regCarlsonRSlit
-- name    : DirichletTransform.mul_carlsonPartialDeriv_add_mul_regCarlsonRSlit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:51:59.537621+00:00
-- url     : https://prove2.me/theorems/f78cfc96-1876-45c3-bf6f-7d2517c5b7ea
-- title:
--   Dirichlet Transform: mul carlson Partial Deriv add mul reg Carlson RSlit
-- statement:
--   Relation 5.9-6(10) on the full parameter and slit-node domain.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitDeriv.lean#L173-L178
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitDeriv.lean#L173-L178

module
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
public import Definitions.hex_f9.hex_17.Def_Carlson_R_SlitRelations
public import Definitions.hex_95.hex_6f.Def_Carlson_R_Deriv
public import Definitions.hex_07.hex_03.Def_SeveralComplexVariables_Derivatives
public import Definitions.hex_09.hex_02.Def_Carlson_R_SlitDeriv
set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.mul_carlsonPartialDeriv_add_mul_regCarlsonRSlit (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRSlitDomain) (i : ι) :
    z i * carlsonPartialDeriv i (regCarlsonRSlit t b) z + b i * regCarlsonRSlit t b z =
      b i * ((∑ j, b j) + t) * regCarlsonRSlit t (addDirichletUnit b i) z := by sorry
