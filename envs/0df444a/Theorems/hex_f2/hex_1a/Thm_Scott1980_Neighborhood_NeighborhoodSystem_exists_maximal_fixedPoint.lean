-- Prove2me | Theorems.hex_f2.hex_1a.Thm_Scott1980_Neighborhood_NeighborhoodSystem_exists_maximal_fixedPoint
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.exists_maximal_fixedPoint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:00:45.254736+00:00
-- url     : https://prove2.me/theorems/f21aba76-a956-5764-a3d4-12f781d09625
-- title:
--   Neighborhood System: exists maximal fixed Point
-- statement:
--   **Exercise 4.15 (Scott 1981, PRG-19).** A monotone `f : |𝒟| → |𝒟|` has a *maximal* fixed point:
--   some `m` with `f(m) = m` that admits no strictly larger fixed point.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise415.lean#L51-L72
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise415.lean#L51-L72

import Definitions.hex_8d.hex_80.Def_Scott1980_Neighborhood_Exercise124
import Definitions.hex_b9.hex_89.Def_Scott1980_Neighborhood_Exercise413
import Definitions.hex_9d.hex_e3.Def_Scott1980_Neighborhood_Exercise415
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.NeighborhoodSystem

theorem Scott1980.Neighborhood.NeighborhoodSystem.exists_maximal_fixedPoint (f : V.Element → V.Element) (hf : Monotone f) :
    ∃ m, f m = m ∧ ∀ y, f y = y → m ≤ y → y ≤ m := by sorry
