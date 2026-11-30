-- Prove2me | Theorems.hex_f4.hex_77.Thm_DirichletTransform_TwoVariable_sub_mul_regAverage_deriv
-- name    : DirichletTransform.TwoVariable.sub_mul_regAverage_deriv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:16:03.937341+00:00
-- url     : https://prove2.me/theorems/f477512e-6c45-5bd9-9c14-14a6c30b2afc
-- title:
--   Two Variable: sub mul reg Average deriv
-- statement:
--   The fundamental theorem for the uniform two-node Dirichlet average.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/L.lean#L55-L72
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/L.lean#L55-L72

module
public import Definitions.hex_7e.hex_18.Def_Carlson_TwoVariable_Basic
public import Definitions.hex_a6.hex_9a.Def_Carlson_L_Deriv
public import Definitions.hex_e7.hex_10.Def_Carlson_L_Properties
public import Definitions.hex_60.hex_72.Def_Carlson_L_SlitRelations
public import Definitions.hex_ba.hex_c1.Def_Dirichlet_Average_NewtonTaylor
public import Definitions.hex_cd.hex_ca.Def_Dirichlet_Average_Bridge
public import Definitions.hex_11.hex_f5.Def_Carlson_TwoVariable_L
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable

theorem DirichletTransform.TwoVariable.sub_mul_regAverage_deriv {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f carlsonRightHalfPlane) (x y : ℂ)
    (hz : pair x y ∈ carlsonRVariableDomain) :
    (x - y) * regCarlsonDirichletAverage (pair 1 1) (pair x y) (deriv f) = f x - f y := by sorry
