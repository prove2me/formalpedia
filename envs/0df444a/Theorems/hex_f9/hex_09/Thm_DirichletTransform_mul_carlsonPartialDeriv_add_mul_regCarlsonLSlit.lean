-- Prove2me | Theorems.hex_f9.hex_09.Thm_DirichletTransform_mul_carlsonPartialDeriv_add_mul_regCarlsonLSlit
-- name    : DirichletTransform.mul_carlsonPartialDeriv_add_mul_regCarlsonLSlit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:39:23.866816+00:00
-- url     : https://prove2.me/theorems/f9095bc0-9b4c-5722-b434-6262e4ea9aab
-- title:
--   Dirichlet Transform: mul carlson Partial Deriv add mul reg Carlson LSlit
-- statement:
--   Carlson (1987), (3.6), including the inhomogeneous R-term and all parameter values.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitDeriv.lean#L166-L172
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitDeriv.lean#L166-L172

module
public import Definitions.hex_60.hex_72.Def_Carlson_L_SlitRelations
public import Definitions.hex_a6.hex_9a.Def_Carlson_L_Deriv
public import Definitions.hex_f4.hex_2f.Def_Carlson_L_SlitDeriv
set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.mul_carlsonPartialDeriv_add_mul_regCarlsonLSlit (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRSlitDomain) (i : ι) :
    z i * carlsonPartialDeriv i (regCarlsonLSlit t b) z + b i * regCarlsonLSlit t b z =
      b i * ((∑ j, b j) + t) * regCarlsonLSlit t (addDirichletUnit b i) z +
        b i * regCarlsonRSlit t (addDirichletUnit b i) z := by sorry
