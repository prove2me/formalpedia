-- Prove2me | Theorems.hex_f6.hex_2b.Thm_Scott1980_Neighborhood_toElementMap_piDUncurried
-- name    : Scott1980.Neighborhood.toElementMap_piDUncurried
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:49:02.048272+00:00
-- url     : https://prove2.me/theorems/f62befb7-b025-57b8-adae-1666b202ea37
-- title:
--   Neighborhood: to Element Map pi DUncurried
-- statement:
--   The Neighborhood construction uses the to Element Map pi DUncurried property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L263-L270
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L263-L270

import Definitions.hex_d4.hex_22.Def_Scott1980_Neighborhood_Exercise826
import Definitions.hex_fb.hex_5c.Def_Scott1980_Neighborhood_Exercise821
import Definitions.hex_42.hex_84.Def_Scott1980_Neighborhood_Exercise827
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.toElementMap_piDUncurried (d : ApproximableMap U U) (φ : (funSpace U U).Element)
    (t : U.Element) :
    (piDUncurried d).toElementMap (pair φ t) =
      (toApproxMap (jArrow.toElementMap (subU.toElementMap (d.toElementMap
          (subU.toElementMap t))))).toElementMap
        ((toApproxMap φ).toElementMap (subU.toElementMap t)) := by sorry
