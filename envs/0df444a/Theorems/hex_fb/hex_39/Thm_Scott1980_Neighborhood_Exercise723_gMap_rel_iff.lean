-- Prove2me | Theorems.hex_fb.hex_39.Thm_Scott1980_Neighborhood_Exercise723_gMap_rel_iff
-- name    : Scott1980.Neighborhood.Exercise723.gMap_rel_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:17:04.82365+00:00
-- url     : https://prove2.me/theorems/fb39b5c5-343e-5979-80ae-252342d6d1e8
-- title:
--   Exercise723: g Map rel iff
-- statement:
--   `gMap`'s neighbourhood relation on indices: `nbhd n ∪ nbhd m` relates to `nbhd k` iff
--   `nbhd k`'s excluded set fits inside `Fun (nbhd n)ᶜ (nbhd m)ᶜ`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise723.lean#L1095-L1102
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise723.lean#L1095-L1102

import Definitions.hex_b5.hex_0c.Def_Scott1980_Neighborhood_Example78
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_d1.hex_69.Def_Scott1980_Neighborhood_Exercise514
import Definitions.hex_a0.hex_50.Def_Scott1980_Neighborhood_Exercise723
import Theorems.hex_b8.hex_d3.Thm_Scott1980_Neighborhood_Exercise514_Fun_mono
import Theorems.hex_80.hex_e1.Thm_Scott1980_Neighborhood_Exercise514_num_succ_left_gt
import Theorems.hex_ae.hex_e2.Thm_Scott1980_Neighborhood_Exercise514_tag_cons
import Theorems.hex_ad.hex_9d.Thm_Scott1980_Neighborhood_Exercise514_tag_injective
import Theorems.hex_21.hex_e7.Thm_Scott1980_Neighborhood_Exercise514_tag_nil
attribute [local simp] Scott1980.Neighborhood.Exercise514.tag_cons
attribute [local simp] Scott1980.Neighborhood.Exercise514.tag_nil


set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise723
open Scott1980.Neighborhood Example78 NeighborhoodSystem Domain.Recursive
open Scott1980.Neighborhood.Exercise513 (tri num numP unnum nextCell numP_unnum)
open Scott1980.Neighborhood.Exercise514 (tag tag_nil tag_cons Fun Fun_mono entries
  num_succ_left_gt tag_injective)

theorem Scott1980.Neighborhood.Exercise723.gMap_rel_iff (n m k : ℕ) :
    gMap.rel (prodNbhd (nbhd n) (nbhd m)) (nbhd k) ↔ (nbhd k)ᶜ ⊆ Fun (nbhd n)ᶜ (nbhd m)ᶜ := by sorry
