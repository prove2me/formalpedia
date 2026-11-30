-- Prove2me | Theorems.hex_ff.hex_30.Thm_DirichletTransform_carlsonRPositiveRayIntegral_eq
-- name    : DirichletTransform.carlsonRPositiveRayIntegral_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:59:06.153714+00:00
-- url     : https://prove2.me/theorems/ff30a1b0-abf5-53af-ba1c-11546e1f3441
-- title:
--   Dirichlet Transform: carlson RPositive Ray Integral eq
-- statement:
--   Carlson's Theorem 6.8-1 in positive-ray form.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SingleIntegral/PositiveRay.lean#L184-L194
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SingleIntegral/PositiveRay.lean#L184-L194

module
public import Definitions.hex_d6.hex_e9.Def_Carlson_R_SingleIntegral_Continuation
public import Definitions.hex_64.hex_d6.Def_Carlson_R_SingleIntegral_PositiveRay
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.carlsonRPositiveRayIntegral_eq
    {a a' : ℂ} {b z : ι → ℂ}
    (ha : 0 < a.re) (ha' : 0 < a'.re)
    (hsum : a + a' = ∑ i, b i)
    (hb : b ∈ mvBetaConvergent)
    (hz : z ∈ carlsonRVariableDomain) :
    carlsonRPositiveRayIntegral a b z =
      betaIntegral a a' * carlsonRIntegral (-a') b z := by sorry
