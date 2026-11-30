-- Prove2me | Theorems.hex_e3.hex_80.Thm_Scott1980_Neighborhood_minLevel_le
-- name    : Scott1980.Neighborhood.minLevel_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:22:00.83813+00:00
-- url     : https://prove2.me/theorems/e380b059-6dd1-5f8b-8479-304c83fccd73
-- title:
--   Neighborhood: min Level le
-- statement:
--   The Neighborhood construction uses the min Level le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/MinLevel.lean#L227-L231
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/MinLevel.lean#L227-L231

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
import Definitions.hex_c6.hex_38.Def_Scott1980_Neighborhood_MinLevel
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.minLevel_le (k m : ℕ) : minLevel k m ≤ k := by sorry
