-- Prove2me | Theorems.hex_e8.hex_cb.Thm_Scott1980_Neighborhood_Exercise514_mem_entries
-- name    : Scott1980.Neighborhood.Exercise514.mem_entries
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:47:15.072287+00:00
-- url     : https://prove2.me/theorems/e8cbe9b2-05a4-5dab-8cda-6ae348098c5e
-- title:
--   Exercise514: mem entries
-- statement:
--   The Exercise514 construction uses the mem entries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise514.lean#L134-L134
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise514.lean#L134-L134

import Definitions.hex_63.hex_e8.Def_Scott1980_Neighborhood_Exercise513
import Mathlib.Data.List.Basic
import Definitions.hex_d1.hex_69.Def_Scott1980_Neighborhood_Exercise514
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise514
open Scott1980.Neighborhood.Exercise513

theorem Scott1980.Neighborhood.Exercise514.mem_entries {n : ℕ} {ns : List ℕ} : n ∈ entries ns ↔ n ∈ ns := by sorry
