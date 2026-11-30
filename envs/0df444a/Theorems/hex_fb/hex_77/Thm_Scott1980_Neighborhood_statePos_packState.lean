-- Prove2me | Theorems.hex_fb.hex_77.Thm_Scott1980_Neighborhood_statePos_packState
-- name    : Scott1980.Neighborhood.statePos_packState
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:54:37.192433+00:00
-- url     : https://prove2.me/theorems/fb7712ce-85cf-5099-81ef-49cfbff3e6d8
-- title:
--   Neighborhood: state Pos pack State
-- statement:
--   The Neighborhood construction uses the state Pos pack State property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L178-L179
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L178-L179

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {E : NeighborhoodSystem α} (Q : ComputablePresentation E)

theorem Scott1980.Neighborhood.statePos_packState (a b c d : ℕ) : statePos (packState a b c d) = b := by sorry
