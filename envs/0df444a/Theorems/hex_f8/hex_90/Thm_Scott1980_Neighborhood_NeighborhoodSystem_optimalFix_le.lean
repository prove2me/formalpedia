-- Prove2me | Theorems.hex_f8.hex_90.Thm_Scott1980_Neighborhood_NeighborhoodSystem_optimalFix_le
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.optimalFix_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:00:54.508841+00:00
-- url     : https://prove2.me/theorems/f890235a-b6a6-429e-94d5-75049a7e0758
-- title:
--   Neighborhood System: optimal Fix le
-- statement:
--   **Exercise 4.16 (Scott 1981, PRG-19).** `optimalFix S` lies below every member of `S`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise416.lean#L70-L73
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise416.lean#L70-L73

import Definitions.hex_b9.hex_89.Def_Scott1980_Neighborhood_Exercise413
import Definitions.hex_9d.hex_e3.Def_Scott1980_Neighborhood_Exercise415
import Definitions.hex_8d.hex_b7.Def_Scott1980_Neighborhood_Exercise416
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.NeighborhoodSystem

theorem Scott1980.Neighborhood.NeighborhoodSystem.optimalFix_le (f : V.Element → V.Element) (hf : Monotone f) (S : Set V.Element)
    (hS : S.Nonempty) (hfix : ∀ s ∈ S, f s = s) {s : V.Element} (hs : s ∈ S) :
    optimalFix f hf S hS hfix ≤ s := by sorry
