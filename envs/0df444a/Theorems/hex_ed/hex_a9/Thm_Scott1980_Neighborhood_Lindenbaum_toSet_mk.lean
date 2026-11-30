-- Prove2me | Theorems.hex_ed.hex_a9.Thm_Scott1980_Neighborhood_Lindenbaum_toSet_mk
-- name    : Scott1980.Neighborhood.Lindenbaum.toSet_mk
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:42:47.420205+00:00
-- url     : https://prove2.me/theorems/eda98204-fd88-57c1-82e1-efd7ca065478
-- title:
--   Lindenbaum: to Set mk
-- statement:
--   The Lindenbaum construction uses the to Set mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise813b.lean#L198-L199
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise813b.lean#L198-L199

import Definitions.hex_3e.hex_30.Def_Scott1980_Neighborhood_Exercise813a
import Definitions.hex_b6.hex_c6.Def_Scott1980_Neighborhood_Exercise813b
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood

theorem Scott1980.Neighborhood.Lindenbaum.toSet_mk (φ : Formula) :
    Lindenbaum.toSet ⟦φ⟧ = evalSet φ := by sorry

attribute [defeq] Scott1980.Neighborhood.Lindenbaum.toSet_mk
