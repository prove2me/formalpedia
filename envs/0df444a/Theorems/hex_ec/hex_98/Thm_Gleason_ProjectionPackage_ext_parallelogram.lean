-- Prove2me | Theorems.hex_ec.hex_98.Thm_Gleason_ProjectionPackage_ext_parallelogram
-- name    : Gleason.ProjectionPackage.ext_parallelogram
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:59:06.775187+00:00
-- url     : https://prove2.me/theorems/ec982a88-08f7-49dc-8460-78da63661314
-- title:
--   Projection Package: ext parallelogram
-- statement:
--   **The parallelogram law on `ℂᴺ`.** For linearly independent vectors, Gram–Schmidt
--   reduces to an orthonormal pair, where `ext` is a Hermitian form. Zero vectors and
--   linearly dependent pairs are handled by homogeneity.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/FrameFunction.lean#L451-L502
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/FrameFunction.lean#L451-L502

module
public import Definitions.hex_cf.hex_e4.Def_GleasonFinite_Gleason_Descent
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Definitions.hex_0f.hex_20.Def_GleasonFinite_Gleason_FrameFunction
set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace
open Gleason
variable {N : ℕ}
open Gleason.ProjectionPackage
variable (OP : ProjectionPackage N)

theorem Gleason.ProjectionPackage.ext_parallelogram (hreg : IsRealPlaneRegular OP.frame) (u v : EuclideanSpace ℂ (Fin N)) :
    OP.ext (u + v) + OP.ext (u - v) = 2 * OP.ext u + 2 * OP.ext v := by sorry
