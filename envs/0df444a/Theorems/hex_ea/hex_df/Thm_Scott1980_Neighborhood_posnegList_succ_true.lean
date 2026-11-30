-- Prove2me | Theorems.hex_ea.hex_df.Thm_Scott1980_Neighborhood_posnegList_succ_true
-- name    : Scott1980.Neighborhood.posnegList_succ_true
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:04:08.602371+00:00
-- url     : https://prove2.me/theorems/eadfd91b-ed59-5d7b-ac32-45ef76e39fa4
-- title:
--   Neighborhood: posneg List succ true
-- statement:
--   The Neighborhood construction uses the posneg List succ true property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88b.lean#L128-L131
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88b.lean#L128-L131

import Definitions.hex_da.hex_40.Def_Scott1980_Neighborhood_DAtomDecidable
import Definitions.hex_bf.hex_1c.Def_Scott1980_Neighborhood_SplitU
import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.posnegList_succ_true {δ : ℕ → Bool} {n : ℕ} (h : δ n = true) :
    posnegList δ (n + 1) = ((posnegList δ n).1 ++ [n], (posnegList δ n).2) := by sorry
