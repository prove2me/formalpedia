-- Prove2me | Theorems.hex_ef.hex_89.Thm_Scott1980_Neighborhood_primrec_qpNonemptyBop
-- name    : Scott1980.Neighborhood.primrec_qpNonemptyBop
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:15:43.493864+00:00
-- url     : https://prove2.me/theorems/ef8978e1-b76b-556a-b4a1-d454b83b7040
-- title:
--   Neighborhood: primrec qp Nonempty Bop
-- statement:
--   The Neighborhood construction uses the primrec qp Nonempty Bop property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L399-L400
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/IntervalPrimrec.lean#L399-L400

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.primrec_qpNonemptyBop : Nat.Primrec qpNonemptyBop := by sorry
