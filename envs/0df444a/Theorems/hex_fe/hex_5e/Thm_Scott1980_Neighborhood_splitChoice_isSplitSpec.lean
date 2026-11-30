-- Prove2me | Theorems.hex_fe.hex_5e.Thm_Scott1980_Neighborhood_splitChoice_isSplitSpec
-- name    : Scott1980.Neighborhood.splitChoice_isSplitSpec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:36:23.599649+00:00
-- url     : https://prove2.me/theorems/fe5ea7b0-5fee-455a-afe4-c2924308d4e7
-- title:
--   Neighborhood: split Choice is Split Spec
-- statement:
--   The Neighborhood construction uses the split Choice is Split Spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88.lean#L210-L215
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88.lean#L210-L215

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Mathlib.Data.Fintype.Pi
import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*}

theorem Scott1980.Neighborhood.splitChoice_isSplitSpec : SplitSpec (α := α) splitChoice := by sorry
