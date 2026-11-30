-- Prove2me | Theorems.hex_ed.hex_a8.Thm_DirichletTransform_TwoVariable_meanSquares_mem_slitDomain
-- name    : DirichletTransform.TwoVariable.meanSquares_mem_slitDomain
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:31:59.929133+00:00
-- url     : https://prove2.me/theorems/eda814c9-0136-52c5-b8fc-4722f3a9098f
-- title:
--   Two Variable: mean Squares mem slit Domain
-- statement:
--   The two transformed mean squares stay on the principal slit branch.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/QuadraticSlit.lean#L48-L55
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/TwoVariable/QuadraticSlit.lean#L48-L55

module
public import Definitions.hex_cf.hex_7a.Def_Carlson_TwoVariable_QuadraticContinuation
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
public import Definitions.hex_05.hex_84.Def_Carlson_TwoVariable_QuadraticSlit
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory Set Filter
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform DirichletTransform.TwoVariable

theorem DirichletTransform.TwoVariable.meanSquares_mem_slitDomain {x y : ℂ} (hx : 0 < x.re) (hy : 0 < y.re) :
    pair (arithmeticMeanSq x y) (geometricMeanSq x y) ∈ carlsonRSlitDomain := by sorry
