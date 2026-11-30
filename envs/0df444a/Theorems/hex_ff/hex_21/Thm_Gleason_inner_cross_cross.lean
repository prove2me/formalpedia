-- Prove2me | Theorems.hex_ff.hex_21.Thm_Gleason_inner_cross_cross
-- name    : Gleason.inner_cross_cross
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:18:20.097801+00:00
-- url     : https://prove2.me/theorems/ff21d72a-dec2-541f-8358-c6760513a853
-- title:
--   Gleason: inner cross cross
-- statement:
--   Lagrange's identity `⟪u × v, w × x⟫ = ⟪u, w⟫⟪v, x⟫ − ⟪u, x⟫⟪v, w⟫`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L74-L76
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L74-L76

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

theorem Gleason.inner_cross_cross (u v w x : EuclideanSpace ℝ (Fin 3)) :
    ⟪cross u v, cross w x⟫_ℝ = ⟪u, w⟫_ℝ * ⟪v, x⟫_ℝ - ⟪u, x⟫_ℝ * ⟪v, w⟫_ℝ := by sorry
