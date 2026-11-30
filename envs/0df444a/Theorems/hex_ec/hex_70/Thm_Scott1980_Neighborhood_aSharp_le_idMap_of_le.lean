-- Prove2me | Theorems.hex_ec.hex_70.Thm_Scott1980_Neighborhood_aSharp_le_idMap_of_le
-- name    : Scott1980.Neighborhood.aSharp_le_idMap_of_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:54:20.028057+00:00
-- url     : https://prove2.me/theorems/ec709b82-eaed-42c9-9940-1fbf83f83df3
-- title:
--   Neighborhood: a Sharp le id Map of le
-- statement:
--   **`a ≤ I ⟹ a§ ≤ I`** (half of "`a` a projection ⟹ `a§` a projection", Proposition 8.10's
--   proof recipe transcribed to `§`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise821.lean#L424-L439
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise821.lean#L424-L439

import Definitions.hex_37.hex_2c.Def_Scott1980_Neighborhood_Exercise717Part2
import Definitions.hex_0e.hex_dc.Def_Scott1980_Neighborhood_Definition89
import Definitions.hex_e2.hex_cf.Def_Scott1980_Neighborhood_Proposition810
import Definitions.hex_df.hex_33.Def_Scott1980_Neighborhood_Proposition810b
import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Definitions.hex_fb.hex_5c.Def_Scott1980_Neighborhood_Exercise821
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Example61 Proposition77 Exercise717 Exercise510
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}
variable {hD : ∀ X, D.mem X → X.Nonempty}
variable {u : ApproximableMap D E} {v : ApproximableMap (prod E E) E}

theorem Scott1980.Neighborhood.aSharp_le_idMap_of_le {a : ApproximableMap U U} (ha : a ≤ idMap U) :
    aSharp a ≤ idMap U := by sorry
