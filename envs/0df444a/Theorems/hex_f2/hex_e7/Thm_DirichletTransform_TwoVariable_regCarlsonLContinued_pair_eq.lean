-- Prove2me | Theorems.hex_f2.hex_e7.Thm_DirichletTransform_TwoVariable_regCarlsonLContinued_pair_eq
-- name    : DirichletTransform.TwoVariable.regCarlsonLContinued_pair_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:29:41.323991+00:00
-- url     : https://prove2.me/theorems/f2e78697-afac-519a-9055-b335830559c5
-- title:
--   Two Variable: reg Carlson LContinued pair eq
-- statement:
--   Compatibility does not require cancelling the Gamma ratio.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/LQuadratic.lean#L125-L134
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/LQuadratic.lean#L125-L134

module
public import Definitions.hex_53.hex_1c.Def_Carlson_TwoVariable_EqualParameter
public import Definitions.hex_e6.hex_00.Def_Carlson_TwoVariable_ParameterSymmetry
public import Definitions.hex_57.hex_f6.Def_Carlson_L_SlitContinuation
public import Definitions.hex_9c.hex_c7.Def_Carlson_TwoVariable_LQuadratic
set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable

theorem DirichletTransform.TwoVariable.regCarlsonLContinued_pair_eq (t β x y : ℂ)
    (hz : pair x y ∈ carlsonRVariableDomain) :
    regCarlsonLContinued t (pair x y) hz (pair β β) =
      quadraticGammaRatio β * regEqualLContinued t x y hz β := by sorry
