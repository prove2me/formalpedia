-- Prove2me | Theorems.hex_f9.hex_1e.Thm_DirichletTransform_TwoVariable_regCarlsonRSlit_parameterInterchange
-- name    : DirichletTransform.TwoVariable.regCarlsonRSlit_parameterInterchange
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:27:54.305259+00:00
-- url     : https://prove2.me/theorems/f91e3dae-fefc-5940-abd7-5c8c34f5fc37
-- title:
--   Two Variable: reg Carlson RSlit parameter Interchange
-- statement:
--   Exponent-parameter interchange at two right-half-plane nodes, with no parameter
--   restrictions and a slit-plane ratio on the transformed side.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/ParameterSymmetry.lean#L208-L214
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/ParameterSymmetry.lean#L208-L214

module
public import Definitions.hex_91.hex_03.Def_Carlson_TwoVariable_RPolynomial
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
public import Definitions.hex_e6.hex_00.Def_Carlson_TwoVariable_ParameterSymmetry
set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable

theorem DirichletTransform.TwoVariable.regCarlsonRSlit_parameterInterchange (t u v : ℂ) {x y : ℂ}
    (hx : 0 < x.re) (hy : 0 < y.re) :
    regCarlsonRSlit t (pair u v) (pair x y) =
      x ^ t * regCarlsonRSlit (-v) (pair (u + v + t) (-t)) (pair 1 (y / x)) := by sorry
