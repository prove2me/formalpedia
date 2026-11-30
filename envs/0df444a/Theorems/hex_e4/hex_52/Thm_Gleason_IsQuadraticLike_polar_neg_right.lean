-- Prove2me | Theorems.hex_e4.hex_52.Thm_Gleason_IsQuadraticLike_polar_neg_right
-- name    : Gleason.IsQuadraticLike.polar_neg_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:13:50.470437+00:00
-- url     : https://prove2.me/theorems/e4521803-12d3-485c-ae90-2c7e9e53ce6c
-- title:
--   Is Quadratic Like: polar neg right
-- statement:
--   `polar q u (−v) = − polar q u v`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Polarization.lean#L205-L207
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Polarization.lean#L205-L207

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
omit hq

theorem Gleason.IsQuadraticLike.polar_neg_right (u v : EuclideanSpace ℂ (Fin N)) :
    polar q u (-v) = - polar q u v := by sorry
