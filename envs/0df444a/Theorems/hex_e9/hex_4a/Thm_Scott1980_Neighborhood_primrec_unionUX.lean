-- Prove2me | Theorems.hex_e9.hex_4a.Thm_Scott1980_Neighborhood_primrec_unionUX
-- name    : Scott1980.Neighborhood.primrec_unionUX
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:04:26.668411+00:00
-- url     : https://prove2.me/theorems/e94a6684-a0cb-570c-ab40-b83a9ee615ba
-- title:
--   Neighborhood: primrec union UX
-- statement:
--   The Neighborhood construction uses the primrec union UX property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L112-L116
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L112-L116

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.primrec_unionUX : Nat.Primrec (fun t : ℕ => unionUX t.unpair.1 t.unpair.2) := by sorry
