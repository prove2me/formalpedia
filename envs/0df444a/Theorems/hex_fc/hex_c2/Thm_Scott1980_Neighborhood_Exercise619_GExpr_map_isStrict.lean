-- Prove2me | Theorems.hex_fc.hex_c2.Thm_Scott1980_Neighborhood_Exercise619_GExpr_map_isStrict
-- name    : Scott1980.Neighborhood.Exercise619.GExpr.map_isStrict
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:20:48.513065+00:00
-- url     : https://prove2.me/theorems/fcc2b957-57e7-58aa-b3a5-5b41a12f9c4f
-- title:
--   GExpr: map is Strict
-- statement:
--   **Every `T` preserves strictness.**
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise621.lean#L602-L609
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise621.lean#L602-L609

import Definitions.hex_83.hex_a3.Def_Scott1980_Neighborhood_Exercise619PartB
import Definitions.hex_fd.hex_e3.Def_Scott1980_Neighborhood_Exercise621
import Theorems.hex_c4.hex_b6.Thm_Scott1980_Neighborhood_Exercise619_FExpr_map_isStrict

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise510
open Scott1980.Neighborhood.Exercise619
variable {D₀ D₁ : NeighborhoodSystem Str}
variable {h₀ : ∀ X, D₀.mem X → X.Nonempty} {h₁ : ∀ Y, D₁.mem Y → Y.Nonempty}
variable {A₀ A₁ B₀ B₁ : ScottSys}
variable {C₀ C₁ : ScottSys}

theorem Scott1980.Neighborhood.Exercise619.GExpr.map_isStrict : (T : GExpr) → {X Y : ScottSys} → (f : ApproximableMap X.sys Y.sys) →
    IsStrict f → IsStrict (T.map f)
  := by sorry
