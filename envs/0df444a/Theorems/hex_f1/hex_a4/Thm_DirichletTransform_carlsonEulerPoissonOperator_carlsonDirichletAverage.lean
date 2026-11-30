-- Prove2me | Theorems.hex_f1.hex_a4.Thm_DirichletTransform_carlsonEulerPoissonOperator_carlsonDirichletAverage
-- name    : DirichletTransform.carlsonEulerPoissonOperator_carlsonDirichletAverage
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:19:59.886175+00:00
-- url     : https://prove2.me/theorems/f1a48ed4-dd32-536b-893b-dfccb0a5ef1e
-- title:
--   Dirichlet Transform: carlson Euler Poisson Operator carlson Dirichlet Average
-- statement:
--   **Carlson 5.4-1.** The native Carlson Dirichlet average satisfies the Euler--Poisson
--   system on its convergence domain.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Deriv.lean#L181-L190
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Average/Deriv.lean#L181-L190

module
public import Definitions.hex_30.hex_c7.Def_Dirichlet_Average_Associated
public import Definitions.hex_d1.hex_b5.Def_Dirichlet_Transform
public import Definitions.hex_4e.hex_8d.Def_Dirichlet_Average_Deriv
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.carlsonEulerPoissonOperator_carlsonDirichletAverage
    {Ω : Set ℂ} (hΩopen : IsOpen Ω) (hΩconv : Convex ℝ Ω)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f Ω)
    {b z : ι → ℂ} (hb : b ∈ mvBetaConvergent) (hz : Set.range z ⊆ Ω)
    (i j : ι) :
    carlsonEulerPoissonOperator i j b z
      (fun w => Gamma (∑ k, b k) * regCarlsonDirichletAverage b w f) = 0 := by sorry
