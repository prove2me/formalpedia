-- Prove2me | Theorems.hex_f2.hex_c5.Thm_Scott1980_Neighborhood_Otop_ne_Obot
-- name    : Scott1980.Neighborhood.Otop_ne_Obot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:39:16.823528+00:00
-- url     : https://prove2.me/theorems/f2c5cb17-af9e-546b-8d3a-33cf01f9a090
-- title:
--   Neighborhood: Otop ne Obot
-- statement:
--   The Neighborhood construction uses the Otop ne Obot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example84.lean#L101-L106
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example84.lean#L101-L106

import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_f1.hex_29.Def_Scott1980_Neighborhood_Example84
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap ApproximableMap₂

theorem Scott1980.Neighborhood.Otop_ne_Obot : Otop ≠ O.bot := by sorry
