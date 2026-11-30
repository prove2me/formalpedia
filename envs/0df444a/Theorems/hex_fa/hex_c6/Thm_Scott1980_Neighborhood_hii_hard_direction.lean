-- Prove2me | Theorems.hex_fa.hex_c6.Thm_Scott1980_Neighborhood_hii_hard_direction
-- name    : Scott1980.Neighborhood.hii_hard_direction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:00:28.629011+00:00
-- url     : https://prove2.me/theorems/fac61375-7610-49b4-888b-eb6478866734
-- title:
--   Neighborhood: hii hard direction
-- statement:
--   **Exercise 8.27(b)(3), the `⟹` half, closed for any `d` at all.** Destructure the general
--   `Y : Set (ApproximableMap U U)` via `funSpace_mem_iff` into `Y = stepFun L`, then apply
--   `exists_X_of_mem_stepFun`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L797-L802
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L797-L802

import Definitions.hex_d4.hex_22.Def_Scott1980_Neighborhood_Exercise826
import Definitions.hex_fb.hex_5c.Def_Scott1980_Neighborhood_Exercise821
import Definitions.hex_42.hex_84.Def_Scott1980_Neighborhood_Exercise827
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.hii_hard_direction (d : ApproximableMap U U) (x : (funSpace U U).Element)
    {Y : Set (ApproximableMap U U)} (hYE : (funSpace U U).mem Y)
    (hmem : piDApply d (toApproxMap x) ∈ Y) :
    ∃ X, x.mem X ∧ X ⊆ Y ∧ (piD d).rel X X := by sorry
