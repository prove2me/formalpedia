-- Prove2me | Theorems.hex_fc.hex_4b.Thm_DirichletTransform_TwoVariable_regEqualLContinued_secondQuadratic
-- name    : DirichletTransform.TwoVariable.regEqualLContinued_secondQuadratic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:35:06.30313+00:00
-- url     : https://prove2.me/theorems/fc4bdb5d-db1f-5242-bb81-9edb0c516333
-- title:
--   Two Variable: reg Equal LContinued second Quadratic
-- statement:
--   Carlson (1987), (6.5) with the first forms of (6.6) and (6.7), for all
--   complex parameters. No Gamma factor is cancelled in this normalization.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/LQuadratic.lean#L296-L308
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/LQuadratic.lean#L296-L308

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

theorem DirichletTransform.TwoVariable.regEqualLContinued_secondQuadratic (t β x y : ℂ)
    (hz : SecondQuadraticDomain x y) :
    regEqualLContinued t (x ^ 2) (y ^ 2) hz.1 β =
      regCarlsonLSlit t (pair (2 * β + t) (1 / 2 - β - t))
        (pair (arithmeticMeanSq x y) (geometricMeanSq x y)) -
      geometricMeanSq x y ^ t * regCarlsonLSlit (-(2 * β + t))
        (pair (-t) (β + 1 / 2 + t))
        (pair (arithmeticMeanSq x y / geometricMeanSq x y) 1) := by sorry
