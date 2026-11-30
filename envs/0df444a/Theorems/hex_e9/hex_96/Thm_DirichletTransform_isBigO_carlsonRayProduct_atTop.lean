-- Prove2me | Theorems.hex_e9.hex_96.Thm_DirichletTransform_isBigO_carlsonRayProduct_atTop
-- name    : DirichletTransform.isBigO_carlsonRayProduct_atTop
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:04:34.621644+00:00
-- url     : https://prove2.me/theorems/e996d54e-93c0-4eb9-b100-fc22a0836ce1
-- title:
--   Dirichlet Transform: is Big O carlson Ray Product at Top
-- statement:
--   A ray product has the growth predicted by the sum of the real parts of its exponents.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/RayKernel.lean#L62-L74
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/RayKernel.lean#L62-L74

module
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
public import Definitions.hex_64.hex_d6.Def_Carlson_R_SingleIntegral_PositiveRay
public import Mathlib.Analysis.MellinTransform
public import Definitions.hex_80.hex_13.Def_Carlson_R_RayKernel
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory Filter Asymptotics
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.isBigO_carlsonRayProduct_atTop (c : ι → ℂ) {z : ι → ℂ}
    (hz : z ∈ carlsonRVariableDomain) :
    carlsonRayProduct c z =O[atTop] (fun x : ℝ => x ^ (∑ i, c i).re) := by sorry
