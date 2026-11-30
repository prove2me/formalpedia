-- Prove2me | Theorems.hex_e9.hex_93.Thm_ProbabilityTheory_mvRealBeta_eq_integral
-- name    : ProbabilityTheory.mvRealBeta_eq_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T09:06:39.618781+00:00
-- url     : https://prove2.me/theorems/e9933017-7be1-401b-a8be-5f11dccba5c2
-- title:
--   Probability Theory: mv Real Beta eq integral
-- statement:
--   The integral representation of `mvRealBeta`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Integral/Real.lean#L201-L230
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/Integral/Real.lean#L201-L230

module
public import Definitions.hex_3f.hex_b8.Def_Dirichlet_Beta_Real
public import Definitions.hex_88.hex_be.Def_StdSimplexMeasure_Integral
public import Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
import all Definitions.hex_a1.hex_c4.Def_StdSimplexMeasure_Measure_Basic
public import Definitions.hex_d1.hex_96.Def_Dirichlet_Integral_Real
set_option autoImplicit true
@[expose] public section
open Real MeasureTheory MeasureTheory.Measure
open scoped ENNReal Classical
public section
noncomputable section
open ProbabilityTheory
variable {ι : Type*} [Fintype ι]

theorem ProbabilityTheory.mvRealBeta_eq_integral {b : ι → ℝ} (hb : b ∈ mvRealBetaDomain) :
    mvRealBeta b =
      ∫ u in Convexity.StdSimplex.coordinateSet ℝ ι, ∏ i, u i ^ (b i - 1) ∂stdSimplexMeasure := by sorry
