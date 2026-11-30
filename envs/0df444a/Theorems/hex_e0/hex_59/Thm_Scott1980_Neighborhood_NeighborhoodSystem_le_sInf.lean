-- Prove2me | Theorems.hex_e0.hex_59.Thm_Scott1980_Neighborhood_NeighborhoodSystem_le_sInf
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.le_sInf
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:07:31.193489+00:00
-- url     : https://prove2.me/theorems/e0592c96-3d63-5020-b03b-1224dd674d2c
-- title:
--   Neighborhood System: le s Inf
-- statement:
--   `sInf F` is the **greatest** lower bound of `F`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise118.lean#L115-L117
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise118.lean#L115-L117

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_64.hex_f6.Def_Scott1980_Neighborhood_Exercise118
set_option autoImplicit true
set_option linter.unusedSimpArgs false
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.NeighborhoodSystem.le_sInf (F : Set V.Element) (hF : F.Nonempty) (y : V.Element) (h : ∀ x ∈ F, y ≤ x) :
    y ≤ V.sInf F hF := by sorry
