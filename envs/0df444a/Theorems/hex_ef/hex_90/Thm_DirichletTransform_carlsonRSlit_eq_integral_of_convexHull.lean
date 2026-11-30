-- Prove2me | Theorems.hex_ef.hex_90.Thm_DirichletTransform_carlsonRSlit_eq_integral_of_convexHull
-- name    : DirichletTransform.carlsonRSlit_eq_integral_of_convexHull
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:43:29.858529+00:00
-- url     : https://prove2.me/theorems/ef9077da-b32a-45ad-83e8-5aadc42e37a4
-- title:
--   Dirichlet Transform: carlson RSlit eq integral of convex Hull
-- statement:
--   The same native agreement with the ordinary normalization.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitIntegral.lean#L62-L65
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SlitIntegral.lean#L62-L65

module
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
public import Definitions.hex_bf.hex_90.Def_Dirichlet_Average_IntegralDomain
public import Definitions.hex_c1.hex_3a.Def_Dirichlet_Average_CauchyContinuation
public import Definitions.hex_2c.hex_52.Def_Carlson_R_SlitIntegral
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory Set Metric
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.carlsonRSlit_eq_integral_of_convexHull (t : ℂ) {b z : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) (hz : convexHull ℝ (Set.range z) ⊆ slitPlane) :
    carlsonRSlit t b z = carlsonRIntegral t b z := by sorry
