-- Prove2me | Theorems.hex_e5.hex_ed.Thm_DirichletTransform_analyticOnNhd_regCarlsonRSlit_exponent_parameters
-- name    : DirichletTransform.analyticOnNhd_regCarlsonRSlit_exponent_parameters
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:40:16.406586+00:00
-- url     : https://prove2.me/theorems/e5ed1bf8-e5a3-5c45-a565-2a257e535ebf
-- title:
--   Dirichlet Transform: analytic On Nhd reg Carlson RSlit exponent parameters
-- statement:
--   At any fixed slit-plane node vector, regularization makes `R` entire jointly in
--   the exponent and Dirichlet parameters.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitJointAnalytic.lean#L145-L155
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitJointAnalytic.lean#L145-L155

module
public import Definitions.hex_cc.hex_44.Def_Carlson_R_SlitContinuation
public import Definitions.hex_b3.hex_04.Def_Carlson_R_SingleIntegralAnalytic
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
set_option autoImplicit true
@[expose] public section
open Complex Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem DirichletTransform.analyticOnNhd_regCarlsonRSlit_exponent_parameters {z : ι → ℂ}
    (hz : z ∈ carlsonRSlitDomain) :
    AnalyticOnNhd ℂ (fun p : Option ι → ℂ =>
      regCarlsonRSlit (p none) (fun i => p (some i)) z) univ := by sorry
