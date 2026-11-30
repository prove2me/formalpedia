-- Prove2me | Theorems.hex_f6.hex_3f.Thm_Scott1980_Neighborhood_Example24_runMap_rel_cone
-- name    : Scott1980.Neighborhood.Example24.runMap_rel_cone
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:03:32.337918+00:00
-- url     : https://prove2.me/theorems/f63fed8b-c97d-5109-82df-ab0437843cab
-- title:
--   Example24: run Map rel cone
-- statement:
--   **`runMap`'s relation on a cone, read off.** `σΣ* g Y ↔ Y ∈ B ∧ (out σ)Σ* ⊆ Y` — the defining
--   existential collapses since a cone has a *unique* generating prefix (`cone_injective`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example24.lean#L143-L150
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example24.lean#L143-L150

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_4a.hex_1c.Def_Scott1980_Neighborhood_Example24
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example24
open Scott1980.Neighborhood NeighborhoodSystem ExampleB

theorem Scott1980.Neighborhood.Example24.runMap_rel_cone (σ : Str) (Y : Set Str) :
    runMap.rel (cone σ) Y ↔ B.mem Y ∧ cone (out σ) ⊆ Y := by sorry
