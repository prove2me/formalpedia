-- Prove2me | Theorems.hex_ea.hex_ba.Thm_DirichletTransform_realCarlsonDirichletAverage_aggregate
-- name    : DirichletTransform.realCarlsonDirichletAverage_aggregate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:26:09.118131+00:00
-- url     : https://prove2.me/theorems/eaba1385-744b-58bf-ae63-951263ade79a
-- title:
--   Dirichlet Transform: real Carlson Dirichlet Average aggregate
-- statement:
--   Real Dirichlet averages respect any surjective grouping of equal nodes.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Aggregation.lean#L52-L65
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Aggregation.lean#L52-L65

module
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Definitions.hex_0e.hex_a7.Def_Dirichlet_Moments
public import Definitions.hex_6f.hex_28.Def_Dirichlet_Average_Aggregation
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Set
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem DirichletTransform.realCarlsonDirichletAverage_aggregate {q : ι → κ} (hq : Function.Surjective q)
    {b : ι → ℝ} (hb : b ∈ mvRealBetaDomain) (z : κ → ℂ) (f : ℂ → ℂ)
    (hf : ContinuousOn (fun u => f (carlsonAffineForm z u)) (Convexity.StdSimplex.coordinateSet ℝ κ)) :
    realCarlsonDirichletAverage b (z ∘ q) f =
      realCarlsonDirichletAverage (stdSimplexAggregate q b) z f := by sorry
