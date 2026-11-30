-- Prove2me | Theorems.hex_ec.hex_dc.Thm_Scott1980_Neighborhood_minLevel_eq
-- name    : Scott1980.Neighborhood.minLevel_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:22:01.653965+00:00
-- url     : https://prove2.me/theorems/ecdc74e0-0a5b-56ea-973b-f6be92afc253
-- title:
--   Neighborhood: min Level eq
-- statement:
--   **`minLevel` is presentation-independent**: two presentations of the same set have the same
--   minimal level.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/MinLevel.lean#L297-L310
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/MinLevel.lean#L297-L310

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
import Definitions.hex_c6.hex_38.Def_Scott1980_Neighborhood_MinLevel
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.minLevel_eq {k₁ m₁ k₂ m₂ : ℕ} (h : levelSet k₁ m₁ = levelSet k₂ m₂) :
    minLevel k₁ m₁ = minLevel k₂ m₂ := by sorry
