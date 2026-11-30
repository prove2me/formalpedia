-- Prove2me | Theorems.hex_df.hex_27.Thm_Gleason_ProjectionPackage_p_sum_rankOne
-- name    : Gleason.ProjectionPackage.p_sum_rankOne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:41:36.741042+00:00
-- url     : https://prove2.me/theorems/df27ff02-9d54-42d6-8864-de6e6588f06d
-- title:
--   Projection Package: p sum rank One
-- statement:
--   Additivity over the rank-one projections of an orthonormal family.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/ProjectionPackage.lean#L254-L257
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/ProjectionPackage.lean#L254-L257

module
public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {N : ℕ}
open Gleason.ProjectionPackage
variable (OP : ProjectionPackage N)

theorem Gleason.ProjectionPackage.p_sum_rankOne {k : ℕ} {e : Fin k → EuclideanSpace ℂ (Fin N)} (he : Orthonormal ℂ e) :
    OP.p (∑ i, rankOne (e i)) = ∑ i, OP.frame (e i) := by sorry
