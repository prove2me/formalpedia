-- Prove2me | Theorems.hex_ff.hex_e6.Thm_DirichletTransform_regCarlsonRSlit_euler
-- name    : DirichletTransform.regCarlsonRSlit_euler
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:15:46.742256+00:00
-- url     : https://prove2.me/theorems/ffe68463-85a8-4b3c-bdab-ae2731814465
-- title:
--   Dirichlet Transform: reg Carlson RSlit euler
-- statement:
--   Euler inversion (Carlson's Theorem 6.8-3) on the full product slit plane, for all
--   complex exponents and Dirichlet parameters.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/EulerTransform.lean#L146-L171
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/EulerTransform.lean#L146-L171

module
public import Definitions.hex_d6.hex_e9.Def_Carlson_R_SingleIntegral_Continuation
public import Definitions.hex_67.hex_14.Def_Carlson_R_JointParameter
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
public import Definitions.hex_69.hex_cc.Def_Carlson_R_EulerTransform
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regCarlsonRSlit_euler (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRSlitDomain) :
    regCarlsonRSlit t b z =
      (∏ i, z i ^ (-b i)) * regCarlsonRSlit (-(∑ i, b i) - t) b (fun i => (z i)⁻¹) := by sorry
