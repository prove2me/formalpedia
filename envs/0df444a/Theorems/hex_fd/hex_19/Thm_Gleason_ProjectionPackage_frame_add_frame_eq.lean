-- Prove2me | Theorems.hex_fd.hex_19.Thm_Gleason_ProjectionPackage_frame_add_frame_eq
-- name    : Gleason.ProjectionPackage.frame_add_frame_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:52:23.82041+00:00
-- url     : https://prove2.me/theorems/fd19587c-3614-4f76-b503-7eabda240537
-- title:
--   Projection Package: frame add frame eq
-- statement:
--   **Two orthonormal pairs with the same projector have the same weight.**
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/FrameFunction.lean#L202-L205
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/FrameFunction.lean#L202-L205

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

theorem Gleason.ProjectionPackage.frame_add_frame_eq {x y w w' : EuclideanSpace ℂ (Fin N)} (hxy : Orthonormal ℂ ![x, y])
    (hww : Orthonormal ℂ ![w, w']) (h : rankOne w + rankOne w' = rankOne x + rankOne y) :
    OP.frame w + OP.frame w' = OP.frame x + OP.frame y := by sorry
