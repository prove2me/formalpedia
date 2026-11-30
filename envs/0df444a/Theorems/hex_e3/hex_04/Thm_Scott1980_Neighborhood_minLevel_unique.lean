-- Prove2me | Theorems.hex_e3.hex_04.Thm_Scott1980_Neighborhood_minLevel_unique
-- name    : Scott1980.Neighborhood.minLevel_unique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:29:15.252799+00:00
-- url     : https://prove2.me/theorems/e304a690-f6ab-5b13-b5ad-23c3cb05bdd0
-- title:
--   Neighborhood: min Level unique
-- statement:
--   **`minLevel_unique`**: the packaged crux fact — presentation-independence of both the minimal
--   level and the minimal mask.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/MinLevel.lean#L326-L328
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/MinLevel.lean#L326-L328

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
import Definitions.hex_c6.hex_38.Def_Scott1980_Neighborhood_MinLevel
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.minLevel_unique {k₁ m₁ k₂ m₂ : ℕ} (h : levelSet k₁ m₁ = levelSet k₂ m₂) :
    minLevel k₁ m₁ = minLevel k₂ m₂ ∧ minMask k₁ m₁ = minMask k₂ m₂ := by sorry
