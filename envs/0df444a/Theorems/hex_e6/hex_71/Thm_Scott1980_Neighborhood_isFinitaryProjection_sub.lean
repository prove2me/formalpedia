-- Prove2me | Theorems.hex_e6.hex_71.Thm_Scott1980_Neighborhood_isFinitaryProjection_sub
-- name    : Scott1980.Neighborhood.isFinitaryProjection_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:38:37.517254+00:00
-- url     : https://prove2.me/theorems/e671af81-2d34-5ce6-84c5-004d809b6199
-- title:
--   Neighborhood: is Finitary Projection sub
-- statement:
--   **`sub` is itself a finitary projection on `E → E`'s range** (Theorem 8.6's remark that `sub`
--   restricted to its own range is the identity, i.e. `sub` "is" a projection onto the finitary
--   projections): applying `sub` twice is the same as once (`sub_sub`), and every `sub f` is already a
--   fixed point of `sub` (feed `isFinitaryProjection_of_sub_eq_self (sub_sub f)` back through
--   `sub_eq_self_iff_isFinitaryProjection`) — i.e. `sub f` is *always* a finitary projection, for any
--   `f`, needing no hypothesis on `f` at all.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem86.lean#L185-L186
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem86.lean#L185-L186

import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_d3.hex_d2.Def_Scott1980_Neighborhood_Exercise213
import Definitions.hex_fa.hex_3f.Def_Scott1980_Neighborhood_Proposition611
import Definitions.hex_30.hex_7d.Def_Scott1980_Neighborhood_Theorem86
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u
variable {α : Type u} {E : NeighborhoodSystem α}

theorem Scott1980.Neighborhood.isFinitaryProjection_sub (f : ApproximableMap E E) : IsFinitaryProjection (sub f) := by sorry
