-- Prove2me | Theorems.hex_f5.hex_61.Thm_Scott1980_Neighborhood_primrec_atomStep
-- name    : Scott1980.Neighborhood.primrec_atomStep
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:04:49.614953+00:00
-- url     : https://prove2.me/theorems/f5611c52-8082-58dd-9258-732f47fc5198
-- title:
--   Neighborhood: primrec atom Step
-- statement:
--   The Neighborhood construction uses the primrec atom Step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L215-L258
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L215-L258

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {E : NeighborhoodSystem α} (Q : ComputablePresentation E)

theorem Scott1980.Neighborhood.primrec_atomStep {datomDec : ℕ → ℕ} (hd : Nat.Primrec datomDec) :
    Nat.Primrec (atomStep datomDec) := by sorry
