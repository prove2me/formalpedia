-- Prove2me | Theorems.hex_ff.hex_25.Thm_Gleason_inner_pole_tangent
-- name    : Gleason.inner_pole_tangent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:20:24.093833+00:00
-- url     : https://prove2.me/theorems/ff25c1bf-1cad-4c91-8894-a9f34acee937
-- title:
--   Gleason: inner pole tangent
-- statement:
--   The Gleason construction uses the inner pole tangent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Piron.lean#L258-L260
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Piron.lean#L258-L260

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
variable {p e₁ e₂ : EuclideanSpace ℝ (Fin 3)} (he : Orthonormal ℝ ![p, e₁, e₂])
include he

theorem Gleason.inner_pole_tangent (z : ℂ) : ⟪p, tangent e₁ e₂ z⟫_ℝ = 0 := by sorry
