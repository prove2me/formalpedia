-- Prove2me | Theorems.hex_eb.hex_12.Thm_Scott1980_Neighborhood_NeighborhoodSystem_monoFix_le_preFix
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.monoFix_le_preFix
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:53:43.605922+00:00
-- url     : https://prove2.me/theorems/eb12621e-b830-566f-bb59-b7d25fcc1d36
-- title:
--   Neighborhood System: mono Fix le pre Fix
-- statement:
--   `monoFix f ha ⊑ x` for every pre-fixed point `x` (`f(x) ⊑ x`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise413.lean#L68-L70
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise413.lean#L68-L70

import Definitions.hex_64.hex_f6.Def_Scott1980_Neighborhood_Exercise118
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_b9.hex_89.Def_Scott1980_Neighborhood_Exercise413
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.NeighborhoodSystem

theorem Scott1980.Neighborhood.NeighborhoodSystem.monoFix_le_preFix (f : V.Element → V.Element) {a : V.Element} (ha : f a ≤ a)
    {x : V.Element} (hx : f x ≤ x) : monoFix f ha ≤ x := by sorry
