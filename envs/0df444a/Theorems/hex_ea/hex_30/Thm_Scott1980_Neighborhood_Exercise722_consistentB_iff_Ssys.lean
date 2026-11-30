-- Prove2me | Theorems.hex_ea.hex_30.Thm_Scott1980_Neighborhood_Exercise722_consistentB_iff_Ssys
-- name    : Scott1980.Neighborhood.Exercise722.consistentB_iff_Ssys
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:44:28.118299+00:00
-- url     : https://prove2.me/theorems/ea30303c-597a-5ca8-a469-3fb67e861eab
-- title:
--   Exercise722: consistent B iff Ssys
-- statement:
--   **Definition 7.1 (ii) for encoded neighbourhoods:** when `denote a`, `denote b ∈ S`,
--   `consistentB` agrees with membership of the intersection in `S`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Decide.lean#L478-L481
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Decide.lean#L478-L481

import Definitions.hex_41.hex_65.Def_Scott1980_Neighborhood_Exercise722DFA
import Definitions.hex_97.hex_77.Def_Scott1980_Neighborhood_Exercise722Cat
import Definitions.hex_ab.hex_c8.Def_Scott1980_Neighborhood_Exercise722Words
import Definitions.hex_0c.hex_5b.Def_Scott1980_Neighborhood_Exercise722Decide
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open scoped Computability
open Sum Set
variable {σ₁ σ₂ : Type}
variable {σ : Type}

theorem Scott1980.Neighborhood.Exercise722.consistentB_iff_Ssys (a b : SExpr) (ha : InS (denote a)) (hb : InS (denote b)) :
    consistentB a b = true ↔ InS (denote a ∩ denote b) := by sorry
