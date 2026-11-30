-- Prove2me | Theorems.hex_fd.hex_9d.Thm_Scott1980_Neighborhood_primrec_diffAllCode
-- name    : Scott1980.Neighborhood.primrec_diffAllCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:12:12.681019+00:00
-- url     : https://prove2.me/theorems/fd9d19b6-44b2-5c7f-a5ca-7243fcb051ad
-- title:
--   Neighborhood: primrec diff All Code
-- statement:
--   The Neighborhood construction uses the primrec diff All Code property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L308-L311
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L308-L311

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.primrec_diffAllCode : Nat.Primrec (fun t : ℕ => diffAllCode t.unpair.1 t.unpair.2) := by sorry
