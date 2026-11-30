-- Prove2me | Theorems.hex_e0.hex_4c.Thm_Scott1980_Neighborhood_primrec_atomBase
-- name    : Scott1980.Neighborhood.primrec_atomBase
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:04:48.82675+00:00
-- url     : https://prove2.me/theorems/e04c255b-728a-515d-87e9-740a1ddd1a8c
-- title:
--   Neighborhood: primrec atom Base
-- statement:
--   The Neighborhood construction uses the primrec atom Base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L189-L192
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L189-L192

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {E : NeighborhoodSystem α} (Q : ComputablePresentation E)

theorem Scott1980.Neighborhood.primrec_atomBase : Nat.Primrec atomBase := by sorry
