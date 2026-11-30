-- Prove2me | Theorems.hex_e0.hex_6c.Thm_Scott1980_Neighborhood_Exercise412_elemOne_not_le_elemZero
-- name    : Scott1980.Neighborhood.Exercise412.elemOne_not_le_elemZero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:23:19.89697+00:00
-- url     : https://prove2.me/theorems/e06c2f7c-016e-5ce6-934a-724fbb9ed203
-- title:
--   Exercise412: elem One not le elem Zero
-- statement:
--   The two total elements are incomparable: `elemOne ⋢ elemZero`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise412.lean#L59-L63
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise412.lean#L59-L63

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Definitions.hex_ee.hex_59.Def_Scott1980_Neighborhood_Example12
import Definitions.hex_65.hex_ab.Def_Scott1980_Neighborhood_Exercise412
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise412
open NeighborhoodSystem ApproximableMap Example12 Example12.neighborhoodSystem

theorem Scott1980.Neighborhood.Exercise412.elemOne_not_le_elemZero : ¬ elemOne ≤ elemZero := by sorry
