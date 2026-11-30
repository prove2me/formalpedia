-- Prove2me | Theorems.hex_fc.hex_46.Thm_Gleason_orthonormal_triple_iff
-- name    : Gleason.orthonormal_triple_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:08:41.135784+00:00
-- url     : https://prove2.me/theorems/fc4682cf-5598-4f7f-a929-b20002dc4b0f
-- title:
--   Gleason: orthonormal triple iff
-- statement:
--   An orthonormal triple of `ℝ³`, unpacked.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L89-L108
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Sphere.lean#L89-L108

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

theorem Gleason.orthonormal_triple_iff {x y z : EuclideanSpace ℝ (Fin 3)} :
    Orthonormal ℝ ![x, y, z] ↔ ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ‖z‖ = 1 ∧
      ⟪x, y⟫_ℝ = 0 ∧ ⟪x, z⟫_ℝ = 0 ∧ ⟪y, z⟫_ℝ = 0 := by sorry
