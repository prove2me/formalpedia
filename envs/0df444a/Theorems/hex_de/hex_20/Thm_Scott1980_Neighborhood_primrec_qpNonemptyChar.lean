-- Prove2me | Theorems.hex_de.hex_20.Thm_Scott1980_Neighborhood_primrec_qpNonemptyChar
-- name    : Scott1980.Neighborhood.primrec_qpNonemptyChar
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:12:35.24486+00:00
-- url     : https://prove2.me/theorems/de20eff4-d3ab-5645-aeed-ace36fd4ec5c
-- title:
--   Neighborhood: primrec qp Nonempty Char
-- statement:
--   The Neighborhood construction uses the primrec qp Nonempty Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L411-L417
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L411-L417

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.primrec_qpNonemptyChar : Nat.Primrec qpNonemptyChar := by sorry
