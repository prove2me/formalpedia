-- Prove2me | Theorems.hex_fc.hex_eb.Thm_DirichletTransform_analyticOnNhd_regCarlsonRIntegral_exponent_parameters
-- name    : DirichletTransform.analyticOnNhd_regCarlsonRIntegral_exponent_parameters
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:23:06.945849+00:00
-- url     : https://prove2.me/theorems/fcebd85d-1a28-5e5e-91cb-2480a8442871
-- title:
--   Dirichlet Transform: analytic On Nhd reg Carlson RIntegral exponent parameters
-- statement:
--   Joint analyticity of the native regularized integral in its exponent and parameters.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/JointParameter.lean#L89-L113
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/JointParameter.lean#L89-L113

module
public import Definitions.hex_f0.hex_b8.Def_Carlson_R_Exponent
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
public import Definitions.hex_c0.hex_f5.Def_SeveralComplexVariables_LocallyBounded
public import Definitions.hex_67.hex_14.Def_Carlson_R_JointParameter
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory MeasureTheory MeasureTheory.Measure Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.analyticOnNhd_regCarlsonRIntegral_exponent_parameters {z : ι → ℂ}
    (hz : z ∈ carlsonRVariableDomain) :
    AnalyticOnNhd ℂ (fun p : Option ι → ℂ =>
      regCarlsonRIntegral (p none) (fun i => p (some i)) z)
      {p | (fun i => p (some i)) ∈ mvBetaConvergent} := by sorry
