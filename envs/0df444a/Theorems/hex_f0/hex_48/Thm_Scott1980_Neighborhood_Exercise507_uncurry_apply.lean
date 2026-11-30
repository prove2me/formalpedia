-- Prove2me | Theorems.hex_f0.hex_48.Thm_Scott1980_Neighborhood_Exercise507_uncurry_apply
-- name    : Scott1980.Neighborhood.Exercise507.uncurry_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:24:53.047929+00:00
-- url     : https://prove2.me/theorems/f048aeeb-7cd8-54d7-afdd-6c8ab67941a5
-- title:
--   Exercise507: uncurry apply
-- statement:
--   **One-argument-at-a-time application.** For `h : D₀ → (D₁ → D₂)`, applying the uncurried map to
--   a `pair` is the same as applying `h` to `x` and then to `y`:
--   `(uncurry h)(⟨x, y⟩) = h(x)(y)`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise507.lean#L62-L67
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise507.lean#L62-L67

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_97.hex_18.Def_Scott1980_Neighborhood_Exercise507
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise507
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
variable {α β γ δ : Type*}
  {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
  {V₂ : NeighborhoodSystem γ} {V₃ : NeighborhoodSystem δ}

theorem Scott1980.Neighborhood.Exercise507.uncurry_apply (h : ApproximableMap V₀ (funSpace V₁ V₂))
    (x : V₀.Element) (y : V₁.Element) :
    (uncurry h).toElementMap (pair x y) =
      (toApproxMap (h.toElementMap x)).toElementMap y := by sorry
