-- Prove2me | Theorems.hex_f4.hex_54.Thm_Scott1980_Neighborhood_primrec_yFoldStep
-- name    : Scott1980.Neighborhood.primrec_yFoldStep
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:06:09.55551+00:00
-- url     : https://prove2.me/theorems/f454ef16-761a-4db5-8a19-81f3a72946e5
-- title:
--   Neighborhood: primrec y Fold Step
-- statement:
--   The Neighborhood construction uses the primrec y Fold Step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L813-L846
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L813-L846

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.primrec_yFoldStep : Nat.Primrec (yFoldStep P) := by sorry
