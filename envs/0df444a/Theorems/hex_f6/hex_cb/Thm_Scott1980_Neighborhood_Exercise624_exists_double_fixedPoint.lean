-- Prove2me | Theorems.hex_f6.hex_cb.Thm_Scott1980_Neighborhood_Exercise624_exists_double_fixedPoint
-- name    : Scott1980.Neighborhood.Exercise624.exists_double_fixedPoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:31:10.552991+00:00
-- url     : https://prove2.me/theorems/f6cbd688-c749-5900-b95e-0da773ce2b8a
-- title:
--   Exercise624: exists double fixed Point
-- statement:
--   **The double fixed point (token level).** There is a pair of token sets `(Γ_D, Γ_E)`, both
--   containing `Λ`, that solve the two coupled token equations `tok(D + (D×E)) = Γ_D` and
--   `tok(D + E) = Γ_E` simultaneously.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise624.lean#L185-L188
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise624.lean#L185-L188

import Definitions.hex_83.hex_a3.Def_Scott1980_Neighborhood_Exercise619PartB
import Definitions.hex_f6.hex_81.Def_Scott1980_Neighborhood_Exercise624
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise624

theorem Scott1980.Neighborhood.Exercise624.exists_double_fixedPoint :
    ∃ Γd Γe : Set Str, ([] : Str) ∈ Γd ∧ ([] : Str) ∈ Γe ∧
      fTok Γd Γe = Γd ∧ gTok Γd Γe = Γe := by sorry
