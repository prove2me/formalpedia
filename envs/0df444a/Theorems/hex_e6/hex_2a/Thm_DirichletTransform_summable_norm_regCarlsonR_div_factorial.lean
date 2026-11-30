-- Prove2me | Theorems.hex_e6.hex_2a.Thm_DirichletTransform_summable_norm_regCarlsonR_div_factorial
-- name    : DirichletTransform.summable_norm_regCarlsonR_div_factorial
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:58:53.75205+00:00
-- url     : https://prove2.me/theorems/e62a2f6f-cadc-5186-8003-a5f3d2eabb7f
-- title:
--   Dirichlet Transform: summable norm reg Carlson R div factorial
-- statement:
--   Carlson's exponential series is absolutely summable at every complex parameter and
--   node vector, including parameters outside the native integral's convergence region.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Series.lean#L56-L62
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Series.lean#L56-L62

module
public import Definitions.hex_a0.hex_e9.Def_Carlson_S_Basic
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Definitions.hex_29.hex_8e.Def_Carlson_RPolynomial_PowerSeries
public import Definitions.hex_a6.hex_5e.Def_Carlson_RPolynomial_Estimates
public import Definitions.hex_83.hex_8c.Def_SeveralComplexVariables_LocallyUniform
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Definitions.hex_d5.hex_e4.Def_Carlson_S_Series
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.summable_norm_regCarlsonR_div_factorial (z b : ι → ℂ) :
    Summable fun n : ℕ ↦ ‖(Nat.factorial n : ℂ)⁻¹ * regCarlsonR n z b‖ := by sorry
