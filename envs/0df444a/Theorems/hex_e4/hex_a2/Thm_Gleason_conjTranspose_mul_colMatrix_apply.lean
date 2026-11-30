-- Prove2me | Theorems.hex_e4.hex_a2.Thm_Gleason_conjTranspose_mul_colMatrix_apply
-- name    : Gleason.conjTranspose_mul_colMatrix_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T08:46:52.281266+00:00
-- url     : https://prove2.me/theorems/e4a24ead-7d4e-44d5-a6e1-b00e62b5827c
-- title:
--   Gleason: conj Transpose mul col Matrix apply
-- statement:
--   The Gram matrix of a family: `(Eᴴ E) i j = ⟪e i, e j⟫`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/ProjectionPackage.lean#L77-L80
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/ProjectionPackage.lean#L77-L80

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
variable {𝕜 : Type*} [RCLike 𝕜] {N k : ℕ}

theorem Gleason.conjTranspose_mul_colMatrix_apply (e : Fin k → EuclideanSpace 𝕜 (Fin N)) (i j : Fin k) :
    ((colMatrix e)ᴴ * colMatrix e) i j = ⟪e i, e j⟫_𝕜 := by sorry
