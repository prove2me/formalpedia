-- Prove2me | Theorems.hex_e7.hex_be.Thm_Gleason_ProjectionPackage_norm_realCombination
-- name    : Gleason.ProjectionPackage.norm_realCombination
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:33:00.235326+00:00
-- url     : https://prove2.me/theorems/e7be4e13-c447-4e20-a045-66ea042d747b
-- title:
--   Projection Package: norm real Combination
-- statement:
--   A real unit vector transports to a complex unit vector.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/ProjectionPackage.lean#L336-L352
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/ProjectionPackage.lean#L336-L352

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

theorem Gleason.ProjectionPackage.norm_realCombination {k : ℕ} {e : Fin k → EuclideanSpace ℂ (Fin N)}
    (he : Orthonormal ℂ e) {x : EuclideanSpace ℝ (Fin k)} (hx : ‖x‖ = 1) :
    ‖realCombination e x‖ = 1 := by sorry
