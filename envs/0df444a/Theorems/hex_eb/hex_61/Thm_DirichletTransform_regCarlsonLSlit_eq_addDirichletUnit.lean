-- Prove2me | Theorems.hex_eb.hex_61.Thm_DirichletTransform_regCarlsonLSlit_eq_addDirichletUnit
-- name    : DirichletTransform.regCarlsonLSlit_eq_addDirichletUnit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:24:15.735948+00:00
-- url     : https://prove2.me/theorems/eb61a36a-09aa-587e-b755-099a9e878dd1
-- title:
--   Dirichlet Transform: reg Carlson LSlit eq add Dirichlet Unit
-- statement:
--   Equation (3.4), in its division-free parameter-raised form.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitRelations.lean#L50-L71
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/L/SlitRelations.lean#L50-L71

module
public import Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
public import Definitions.hex_98.hex_ce.Def_Carlson_L_Associated
public import Definitions.hex_60.hex_72.Def_Carlson_L_SlitRelations
set_option autoImplicit true
@[expose] public section
open Complex
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regCarlsonLSlit_eq_addDirichletUnit (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRSlitDomain) (i : ι) :
    regCarlsonLSlit t b z =
      ((∑ j, b j) + t) * regCarlsonLSlit t (addDirichletUnit b i) z -
        t * z i * regCarlsonLSlit (t - 1) (addDirichletUnit b i) z +
        regCarlsonRSlit t (addDirichletUnit b i) z -
        z i * regCarlsonRSlit (t - 1) (addDirichletUnit b i) z := by sorry
