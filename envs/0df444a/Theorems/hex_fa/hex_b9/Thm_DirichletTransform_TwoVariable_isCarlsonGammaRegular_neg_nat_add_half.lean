-- Prove2me | Theorems.hex_fa.hex_b9.Thm_DirichletTransform_TwoVariable_isCarlsonGammaRegular_neg_nat_add_half
-- name    : DirichletTransform.TwoVariable.isCarlsonGammaRegular_neg_nat_add_half
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:29:21.355597+00:00
-- url     : https://prove2.me/theorems/fab907c7-100c-4d14-8919-1904306a15a1
-- title:
--   Two Variable: is Carlson Gamma Regular neg nat add half
-- statement:
--   The nonpositive integral parameters are in the ordinary continuation domain.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/EqualParameter.lean#L228-L233
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/EqualParameter.lean#L228-L233

module
public import Definitions.hex_cf.hex_7a.Def_Carlson_TwoVariable_QuadraticContinuation
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Definitions.hex_53.hex_1c.Def_Carlson_TwoVariable_EqualParameter
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable

theorem DirichletTransform.TwoVariable.isCarlsonGammaRegular_neg_nat_add_half (n : ℕ) :
    IsCarlsonGammaRegular (-(n : ℂ) + 1 / 2) := by sorry
