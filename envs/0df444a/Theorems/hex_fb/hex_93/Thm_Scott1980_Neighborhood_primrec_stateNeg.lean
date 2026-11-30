-- Prove2me | Theorems.hex_fb.hex_93.Thm_Scott1980_Neighborhood_primrec_stateNeg
-- name    : Scott1980.Neighborhood.primrec_stateNeg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:58:35.778685+00:00
-- url     : https://prove2.me/theorems/fb93f67e-df95-5bd3-ba85-c1e41f0b6290
-- title:
--   Neighborhood: primrec state Neg
-- statement:
--   The Neighborhood construction uses the primrec state Neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L168-L169
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L168-L169

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {E : NeighborhoodSystem α} (Q : ComputablePresentation E)

theorem Scott1980.Neighborhood.primrec_stateNeg : Nat.Primrec stateNeg := by sorry
