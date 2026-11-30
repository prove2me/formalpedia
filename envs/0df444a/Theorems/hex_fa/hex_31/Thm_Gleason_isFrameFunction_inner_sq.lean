-- Prove2me | Theorems.hex_fa.hex_31.Thm_Gleason_isFrameFunction_inner_sq
-- name    : Gleason.isFrameFunction_inner_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:54:17.978065+00:00
-- url     : https://prove2.me/theorems/fa3167e3-8121-45c8-9ada-4268734a7ede
-- title:
--   Gleason: is Frame Function inner sq
-- statement:
--   `s ↦ ⟪p₀, s⟫²` is a frame function of weight `1` (Parseval).
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L347-L356
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L347-L356

module
public import Definitions.hex_3c.hex_e6.Def_GleasonFinite_Gleason_ProjectionPackage
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
set_option autoImplicit false
@[expose] public section
public section
open Matrix
open scoped Matrix InnerProductSpace
open Gleason

theorem Gleason.isFrameFunction_inner_sq {p₀ : EuclideanSpace ℝ (Fin 3)} (hp₀ : ‖p₀‖ = 1) :
    IsFrameFunction ℝ (fun s => ⟪p₀, s⟫_ℝ ^ 2) 1 := by sorry
