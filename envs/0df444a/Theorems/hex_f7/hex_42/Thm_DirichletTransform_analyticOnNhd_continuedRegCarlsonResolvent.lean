-- Prove2me | Theorems.hex_f7.hex_42.Thm_DirichletTransform_analyticOnNhd_continuedRegCarlsonResolvent
-- name    : DirichletTransform.analyticOnNhd_continuedRegCarlsonResolvent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:40:35.679316+00:00
-- url     : https://prove2.me/theorems/f74209c4-aa91-523d-ab7e-4f59646538cb
-- title:
--   Dirichlet Transform: analytic On Nhd continued Reg Carlson Resolvent
-- statement:
--   Joint analyticity in all parameters, evaluation point, and nodes.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/ResolventContinuation.lean#L98-L115
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/ResolventContinuation.lean#L98-L115

module
public import Definitions.hex_2c.hex_e4.Def_Dirichlet_Average_Cauchy
public import Definitions.hex_a0.hex_59.Def_Dirichlet_Average_JointContinuation
public import Definitions.hex_e9.hex_0f.Def_Dirichlet_Average_ResolventContinuation
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Set Filter Metric
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.analyticOnNhd_continuedRegCarlsonResolvent (n : ℕ) :
    AnalyticOnNhd ℂ
      (fun p : (ι → ℂ) × (ℂ × (ι → ℂ)) =>
        continuedRegCarlsonResolvent n p.1 p.2.2 p.2.1)
      (univ ×ˢ carlsonResolventDomain) := by sorry
