-- Prove2me | Theorems.hex_de.hex_91.Thm_Gleason_lift_tangent_mem_descent_iff
-- name    : Gleason.lift_tangent_mem_descent_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T09:34:59.396541+00:00
-- url     : https://prove2.me/theorems/de91bf31-05e1-4182-a31e-5613885d742e
-- title:
--   Gleason: lift tangent mem descent iff
-- statement:
--   The complex form of the gnomonic dictionary: `lift (tangent w) ∈ descent (lift (tangent z))`
--   iff `Re (w · conj z) = ‖z‖²`.
--
--   Source: https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Piron.lean#L283-L289
-- source:
--   https://github.com/zblore/gleason-finite-lean/blob/3a9449ce0e3e9f9355f15827ce5d99a4460efa0c/GleasonFinite/Gleason/Piron.lean#L283-L289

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

theorem Gleason.lift_tangent_mem_descent_iff {p e₁ e₂ : EuclideanSpace ℝ (Fin 3)}
    (he : Orthonormal ℝ ![p, e₁, e₂]) {z w : ℂ} (hz : z ≠ 0) :
    lift p (tangent e₁ e₂ w) ∈ descent p (lift p (tangent e₁ e₂ z))
      ↔ (w * conj z).re = ‖z‖ ^ 2 := by sorry
