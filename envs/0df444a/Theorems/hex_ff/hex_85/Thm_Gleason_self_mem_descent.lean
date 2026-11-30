-- Prove2me | Theorems.hex_ff.hex_85.Thm_Gleason_self_mem_descent
-- name    : Gleason.self_mem_descent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:27:58.24317+00:00
-- url     : https://prove2.me/theorems/ff855f05-6362-48a9-aa7b-0c056027d82f
-- title:
--   Gleason: self mem descent
-- statement:
--   Every point is on its own descent.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Piron.lean#L104-L106
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Piron.lean#L104-L106

module
public import Definitions.hex_9d.hex_54.Def_GleasonFinite_Gleason_Sphere
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Algebra.Order.Ring.Pow
public import Definitions.hex_79.hex_df.Def_GleasonFinite_Gleason_Piron
set_option autoImplicit false
@[expose] public section
public section
open Matrix Real
open scoped Matrix InnerProductSpace ComplexConjugate
open Gleason

theorem Gleason.self_mem_descent {p s : EuclideanSpace ℝ (Fin 3)} (hs : s ∈ northern p) :
    s ∈ descent p s := by sorry
