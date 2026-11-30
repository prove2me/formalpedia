-- Prove2me | Theorems.hex_e5.hex_61.Thm_Scott1980_Neighborhood_splitU_union
-- name    : Scott1980.Neighborhood.splitU_union
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:03:55.585523+00:00
-- url     : https://prove2.me/theorems/e5611dbb-9d63-5027-b1c5-8f70a58a8e4d
-- title:
--   Neighborhood: split U union
-- statement:
--   **Theorem 8.8(b) Part 4, covering**: `splitULeft`/`splitURight` reunite to `Xₙ`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitU.lean#L291-L300
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitU.lean#L291-L300

import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
import Definitions.hex_bf.hex_1c.Def_Scott1980_Neighborhood_SplitU
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive NeighborhoodSystem

theorem Scott1980.Neighborhood.splitU_union (n : ℕ) : UX (splitULeft n) ∪ UX (splitURight n) = UX n := by sorry
