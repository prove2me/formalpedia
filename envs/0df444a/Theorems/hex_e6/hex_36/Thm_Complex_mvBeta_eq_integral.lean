-- Prove2me | Theorems.hex_e6.hex_36.Thm_Complex_mvBeta_eq_integral
-- name    : Complex.mvBeta_eq_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:22:59.723394+00:00
-- url     : https://prove2.me/theorems/e6362564-af5b-40ac-9ade-cf085c99f8ee
-- title:
--   Complex: mv Beta eq integral
-- statement:
--   The absolutely convergent simplex integral representation of the multivariate Beta
--   function.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Integral/Complex.lean#L209-L334
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Integral/Complex.lean#L209-L334

module
public import Definitions.hex_d1.hex_96.Def_Dirichlet_Integral_Real
public import Definitions.hex_c4.hex_50.Def_Dirichlet_Beta_Complex
public import Definitions.hex_62.hex_34.Def_Dirichlet_Integral_Complex
set_option autoImplicit true
@[expose] public section
open Complex Fintype Filter MeasureTheory MeasureTheory.Measure
open scoped Topology Classical
public section
noncomputable section
open Complex
variable {ι : Type*} [Fintype ι]

theorem Complex.mvBeta_eq_integral {b : ι → ℂ} (hb : b ∈ mvBetaConvergent) :
    mvBeta b = ∫ u in Convexity.StdSimplex.coordinateSet ℝ ι, ∏ i, (u i : ℂ) ^ (b i - 1) ∂stdSimplexMeasure := by sorry
