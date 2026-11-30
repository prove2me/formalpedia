-- Prove2me | Theorems.hex_f3.hex_6a.Thm_Gleason_ProjectionPackage_realRestrict_nonneg
-- name    : Gleason.ProjectionPackage.realRestrict_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:33:39.371863+00:00
-- url     : https://prove2.me/theorems/f36a1117-8b66-479a-adcf-8d7383ad5c6b
-- title:
--   Projection Package: real Restrict nonneg
-- statement:
--   The restriction is nonnegative on the real unit sphere.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/ProjectionPackage.lean#L371-L374
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/ProjectionPackage.lean#L371-L374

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

theorem Gleason.ProjectionPackage.realRestrict_nonneg {k : ℕ} {e : Fin k → EuclideanSpace ℂ (Fin N)}
    (he : Orthonormal ℂ e) {x : EuclideanSpace ℝ (Fin k)} (hx : ‖x‖ = 1) :
    0 ≤ OP.realRestrict e x := by sorry
