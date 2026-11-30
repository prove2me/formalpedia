-- Prove2me | Theorems.hex_f0.hex_68.Thm_Scott1980_Neighborhood_Exercise722_Ssys_embeds
-- name    : Scott1980.Neighborhood.Exercise722.Ssys_embeds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:27:45.526948+00:00
-- url     : https://prove2.me/theorems/f06832f4-9df6-552a-a012-16f4834c764c
-- title:
--   Exercise722: Ssys embeds
-- statement:
--   **New corollary for Exercise 7.22.** Countability is `Ssys_countable` (via `SExpr`), so the
--   first sentence of Theorem 8.8 applies. Scott does not separately state this embedding.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/PalomarExamples.lean#L50-L51
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/PalomarExamples.lean#L50-L51

import Definitions.hex_9f.hex_6d.Def_Scott1980_Neighborhood_Theorem88a
import Definitions.hex_72.hex_82.Def_Scott1980_Neighborhood_Example15
import Definitions.hex_70.hex_0a.Def_Scott1980_Neighborhood_Exercise722Regular
import Definitions.hex_dd.hex_c2.Def_Scott1980_Neighborhood_PalomarExamples
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise722

theorem Scott1980.Neighborhood.Exercise722.Ssys_embeds : Ssys ⊴ U := by sorry
