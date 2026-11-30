-- Prove2me | Theorems.hex_fb.hex_64.Thm_Scott1980_Neighborhood_Example61_dsharp_domain_equation
-- name    : Scott1980.Neighborhood.Example61.dsharp_domain_equation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:57:39.336339+00:00
-- url     : https://prove2.me/theorems/fb6480f3-3ca6-5da1-8632-1fa2d818b285
-- title:
--   Example61: dsharp domain equation
-- statement:
--   **Example 6.1 (Scott 1981, PRG-19) — the domain equation `D^§ ≅ D + (D^§ × D^§)`.** The tree
--   algebra `D^§` is, as a domain, isomorphic to `D + (D^§ × D^§)` — Scott's defining isomorphism, "as can
--   be seen by reference to the equation for `D^§` and the definitions of `+` and `×`".
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example61.lean#L626-L628
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example61.lean#L626-L628

import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_42.hex_a7.Def_Scott1980_Neighborhood_Exercise319Sum
import Definitions.hex_0b.hex_41.Def_Scott1980_Neighborhood_Example61
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
open Scott1980.Neighborhood.Example61
variable {α : Type*}
variable (D : NeighborhoodSystem α) (hD : ∀ X, D.mem X → X.Nonempty)
include hD

theorem Scott1980.Neighborhood.Example61.dsharp_domain_equation :
    Dsharp D hD ≅ᴰ sum D (prod (Dsharp D hD) (Dsharp D hD)) hD (prod_dsharp_nonempty D hD) := by sorry
