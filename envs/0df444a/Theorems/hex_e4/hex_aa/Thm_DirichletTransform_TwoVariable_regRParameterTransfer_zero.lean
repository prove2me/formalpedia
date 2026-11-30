-- Prove2me | Theorems.hex_e4.hex_aa.Thm_DirichletTransform_TwoVariable_regRParameterTransfer_zero
-- name    : DirichletTransform.TwoVariable.regRParameterTransfer_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:37:20.812149+00:00
-- url     : https://prove2.me/theorems/e4aab7ff-c646-5ecf-9e37-d0e8c86597ef
-- title:
--   Two Variable: reg RParameter Transfer zero
-- statement:
--   At degree zero a sum-preserving parameter derivative vanishes.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/LQuadratic.lean#L346-L357
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/LQuadratic.lean#L346-L357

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

theorem DirichletTransform.TwoVariable.regRParameterTransfer_zero (u v x y : ℂ)
    (hz : pair x y ∈ carlsonRVariableDomain) :
    regRParameterTransfer 0 u v x y hz = 0 := by sorry
