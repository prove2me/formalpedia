-- Prove2me | Theorems.hex_f9.hex_1d.Thm_Scott1980_Neighborhood_hxSplit812e
-- name    : Scott1980.Neighborhood.hxSplit812e
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:27:45.58649+00:00
-- url     : https://prove2.me/theorems/f91dd702-f001-5ef4-96bb-b4fc2068f677
-- title:
--   Neighborhood: hx Split812e
-- statement:
--   **`8.12(g)(3)`, `U`-as-prober half**: `splitX812e` also satisfies `SplitSpec'` — completing the
--   concrete-construction half of `8.12(g)(3)` left open by `Exercise812e.lean`'s generic
--   `splitFromBisection_isSplitSpec'`. The extra hypothesis it needs, `∀ j, VX j ≠ ∅`, is immediate:
--   every `VX j` is `V.mem`-genuine (`VComputablePresentation.mem_X`) and `V.mem` structurally excludes
--   `∅` (`V.mem X := ∃ k m, X = levelSet k m ∧ X.Nonempty`, `Exercise812.lean` line 199).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812eD.lean#L142-L144
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812eD.lean#L142-L144

import Definitions.hex_de.hex_d3.Def_Scott1980_Neighborhood_Exercise812e
import Definitions.hex_68.hex_73.Def_Scott1980_Neighborhood_SplitV
import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
import Definitions.hex_2c.hex_c1.Def_Scott1980_Neighborhood_Exercise812eD
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive NeighborhoodSystem

theorem Scott1980.Neighborhood.hxSplit812e : SplitSpec' V splitX812e := by sorry
