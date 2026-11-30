-- Prove2me | Theorems.hex_eb.hex_16.Thm_Scott1980_Neighborhood_V_diffClosed
-- name    : Scott1980.Neighborhood.V_diffClosed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:08:47.150129+00:00
-- url     : https://prove2.me/theorems/eb16a4ce-d206-5026-9692-606e2a3cffec
-- title:
--   Neighborhood: V diff Closed
-- statement:
--   The Neighborhood construction uses the V diff Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812c.lean#L173-L173
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812c.lean#L173-L173

import Definitions.hex_a1.hex_53.Def_Scott1980_Neighborhood_Exercise812
import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88
import Definitions.hex_30.hex_7a.Def_Scott1980_Neighborhood_Exercise812c
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem

theorem Scott1980.Neighborhood.V_diffClosed : V.DiffClosed := by sorry
