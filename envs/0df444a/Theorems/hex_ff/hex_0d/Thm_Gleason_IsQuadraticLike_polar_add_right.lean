-- Prove2me | Theorems.hex_ff.hex_0d.Thm_Gleason_IsQuadraticLike_polar_add_right
-- name    : Gleason.IsQuadraticLike.polar_add_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:15:19.242265+00:00
-- url     : https://prove2.me/theorems/ff0d5389-b4a2-4e3f-9b68-492518a94b5e
-- title:
--   Is Quadratic Like: polar add right
-- statement:
--   Additivity of `polar` in the second slot (by symmetry).
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Polarization.lean#L275-L277
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Polarization.lean#L275-L277

module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Analysis.Complex.Basic
public import Definitions.hex_f2.hex_1b.Def_GleasonFinite_Gleason_Polarization
set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate
open Gleason
variable {N : ℕ}
open Gleason.IsQuadraticLike
variable {q : EuclideanSpace ℂ (Fin N) → ℝ} (hq : IsQuadraticLike q)
include hq

theorem Gleason.IsQuadraticLike.polar_add_right (u v w : EuclideanSpace ℂ (Fin N)) :
    polar q u (v + w) = polar q u v + polar q u w := by sorry
