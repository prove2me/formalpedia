-- Prove2me | Theorems.hex_f3.hex_f5.Thm_Scott1980_Neighborhood_Exercise724_andT_lifted_isComputable
-- name    : Scott1980.Neighborhood.Exercise724.andT_lifted_isComputable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:24:47.757632+00:00
-- url     : https://prove2.me/theorems/f3f58a4c-e4c0-58b0-b05d-14c34c8f44c9
-- title:
--   Exercise724: and T lifted is Computable
-- statement:
--   **Exercise 7.24, fourth claim, `andT` case.** LUCID's pointwise (sequential) conjunction lifts to
--   a computable map of type `(L→T) × (L→T) → (L→T)`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise724.lean#L1503-L1505
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise724.lean#L1503-L1505

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_17.hex_06.Def_Scott1980_Neighborhood_Exercise724
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise724
open NeighborhoodSystem Domain.Recursive
open Scott1980.Neighborhood.Example12 (Token zero one)
variable {β γ δ : Type*}

theorem Scott1980.Neighborhood.Exercise724.andT_lifted_isComputable :
    IsComputableMap (prodPresentation LTpres LTpres) LTpres (pointwiseBin andT) := by sorry
