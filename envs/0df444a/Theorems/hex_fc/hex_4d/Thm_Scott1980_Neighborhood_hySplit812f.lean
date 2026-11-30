-- Prove2me | Theorems.hex_fc.hex_4d.Thm_Scott1980_Neighborhood_hySplit812f
-- name    : Scott1980.Neighborhood.hySplit812f
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:16:02.371195+00:00
-- url     : https://prove2.me/theorems/fc4d8390-a29e-56f7-9953-09e29ea1a865
-- title:
--   Neighborhood: hy Split812f
-- statement:
--   **`8.12(g)(3)`, `V`-as-prober half**: `splitX812f` also satisfies `SplitSpec'`, the mirror
--   image of `Exercise812eD.lean`'s `hxSplit812e`. The extra hypothesis it needs, `∀ j, UX j ≠ ∅`, is
--   immediate from `U_mem_UX`/`U.mem`'s own `X.Nonempty` conjunct (`Definition87.lean` line 96).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812f.lean#L59-L62
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812f.lean#L59-L62

import Definitions.hex_de.hex_d3.Def_Scott1980_Neighborhood_Exercise812e
import Definitions.hex_b6.hex_d1.Def_Scott1980_Neighborhood_UBisection2
import Definitions.hex_ea.hex_07.Def_Scott1980_Neighborhood_VDiff
import Definitions.hex_15.hex_bf.Def_Scott1980_Neighborhood_Exercise812f
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive NeighborhoodSystem

theorem Scott1980.Neighborhood.hySplit812f : SplitSpec' U splitX812f := by sorry
