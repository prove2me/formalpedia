-- Prove2me | Theorems.hex_db.hex_ef.Thm_Scott1980_Neighborhood_Exercise724_andT_isComputable
-- name    : Scott1980.Neighborhood.Exercise724.andT_isComputable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:24:25.655764+00:00
-- url     : https://prove2.me/theorems/dbef9cb5-fb1c-5d35-a042-5879d6895ff8
-- title:
--   Exercise724: and T is Computable
-- statement:
--   **`andT` is a computable map** (relative to `prodPresentation Tpres Tpres` on the input side and
--   `Tpres` on the output side): its neighbourhood relation reduces, via `ofMap₂`'s unfolding and
--   `andFn_Tenum`, to the *decidable* `Tpres`-inclusion relation `X_{andCode (min n 2) (min m 2)} ⊆ Xₖ`,
--   hence is recursively decidable — a fortiori r.e.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise724.lean#L1307-L1338
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise724.lean#L1307-L1338

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_17.hex_06.Def_Scott1980_Neighborhood_Exercise724
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise724
open NeighborhoodSystem Domain.Recursive
open Scott1980.Neighborhood.Example12 (Token zero one)

theorem Scott1980.Neighborhood.Exercise724.andT_isComputable : IsComputableMap (prodPresentation Tpres Tpres) Tpres andT := by sorry
