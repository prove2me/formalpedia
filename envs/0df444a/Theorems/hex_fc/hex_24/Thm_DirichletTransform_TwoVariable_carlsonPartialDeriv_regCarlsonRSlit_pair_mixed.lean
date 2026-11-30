-- Prove2me | Theorems.hex_fc.hex_24.Thm_DirichletTransform_TwoVariable_carlsonPartialDeriv_regCarlsonRSlit_pair_mixed
-- name    : DirichletTransform.TwoVariable.carlsonPartialDeriv_regCarlsonRSlit_pair_mixed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:12:44.474138+00:00
-- url     : https://prove2.me/theorems/fc24ef14-81fb-5960-8dd3-a88c564971ed
-- title:
--   Two Variable: carlson Partial Deriv reg Carlson RSlit pair mixed
-- statement:
--   The two-node mixed derivative, valid even at the exceptional integral exponents.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/R/Associated.lean#L56-L67
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/R/Associated.lean#L56-L67

module
public import Definitions.hex_7e.hex_18.Def_Carlson_TwoVariable_Basic
public import Definitions.hex_2d.hex_08.Def_Carlson_R_SlitRecurrence
public import Definitions.hex_09.hex_02.Def_Carlson_R_SlitDeriv
public import Definitions.hex_e6.hex_da.Def_Carlson_TwoVariable_R_Associated
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable

theorem DirichletTransform.TwoVariable.carlsonPartialDeriv_regCarlsonRSlit_pair_mixed (t u v : ℂ) {x y : ℂ}
    (hz : pair x y ∈ carlsonRSlitDomain) :
    carlsonPartialDeriv 0 (carlsonPartialDeriv 1 (regCarlsonRSlit (t + 1) (pair u v)))
        (pair x y) =
      t * (t + 1) * u * v * regCarlsonRSlit (t - 1) (pair (u + 1) (v + 1)) (pair x y) := by sorry
