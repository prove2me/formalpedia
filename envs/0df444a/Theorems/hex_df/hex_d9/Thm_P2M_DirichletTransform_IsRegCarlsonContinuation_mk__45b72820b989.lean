-- Prove2me | Theorems.hex_df.hex_d9.Thm_P2M_DirichletTransform_IsRegCarlsonContinuation_mk__45b72820b989
-- name    : P2M_DirichletTransform_IsRegCarlsonContinuation_mk__45b72820b989
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:05:27.541061+00:00
-- url     : https://prove2.me/theorems/dfd940cf-effa-5f89-8403-1c023521588b
-- title:
--   P2 M Dirichlet Transform Is Reg Carlson Continuation mk  45b72820b989: P2 M Dirichlet Transform Is Reg Carlson Continuation mk  45b72820b989
-- statement:
--   Construct a regularized Carlson continuation from entire dependence on `b` and agreement
--   with the native integral on the convergence region.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Continuation.lean#L49-L53
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Continuation.lean#L49-L53

module
public import Definitions.hex_d1.hex_b5.Def_Dirichlet_Transform
public import Definitions.hex_4e.hex_8d.Def_Dirichlet_Average_Deriv
public import Definitions.hex_cd.hex_ca.Def_Dirichlet_Average_Bridge
public import Definitions.hex_1a.hex_b3.Def_SeveralComplexVariables_AnalyticUniqueness
public import Mathlib.Analysis.Analytic.Uniqueness
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem P2M_DirichletTransform_IsRegCarlsonContinuation_mk__45b72820b989 {f : ℂ → ℂ} {z : ι → ℂ}
    {G : (ι → ℂ) → ℂ} (hG : AnalyticOnNhd ℂ G Set.univ)
    (hEq : Set.EqOn G (fun b ↦ regCarlsonDirichletAverage b z f) mvBetaConvergent) :
    IsRegCarlsonContinuation f z G := by sorry

alias «DirichletTransform».«IsRegCarlsonContinuation».«mk'» := P2M_DirichletTransform_IsRegCarlsonContinuation_mk__45b72820b989
