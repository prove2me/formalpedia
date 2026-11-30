-- Prove2me | Theorems.hex_fa.hex_7d.Thm_Scott1980_Neighborhood_levelSet_union_same_level
-- name    : Scott1980.Neighborhood.levelSet_union_same_level
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:42:05.878251+00:00
-- url     : https://prove2.me/theorems/fa7d519f-f423-5999-80ac-0555c3b09675
-- title:
--   Neighborhood: level Set union same level
-- statement:
--   The Neighborhood construction uses the level Set union same level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812.lean#L222-L224
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812.lean#L222-L224

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bitwise
import Mathlib.Combinatorics.Colex
import Definitions.hex_a1.hex_53.Def_Scott1980_Neighborhood_Exercise812
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem

theorem Scott1980.Neighborhood.levelSet_union_same_level (k m₁ m₂ : ℕ) :
    levelSet k m₁ ∪ levelSet k m₂ = levelSet k (m₁ ||| m₂) := by sorry
