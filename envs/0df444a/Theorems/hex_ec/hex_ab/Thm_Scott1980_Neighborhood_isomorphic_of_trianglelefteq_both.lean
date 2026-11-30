-- Prove2me | Theorems.hex_ec.hex_ab.Thm_Scott1980_Neighborhood_isomorphic_of_trianglelefteq_both
-- name    : Scott1980.Neighborhood.isomorphic_of_trianglelefteq_both
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:41:30.691059+00:00
-- url     : https://prove2.me/theorems/ecabda18-d8c2-5c1c-b1d4-fc843271f2ab
-- title:
--   Neighborhood: isomorphic of trianglelefteq both
-- statement:
--   **Exercise 6.28 (core).** If `|D|` and `|E|` are finite and `D ⊴ E ⊴ D`, then `D ≅ᴰ E`.
--   The two `⊴`s give mutual order embeddings of the (finite) element domains, and
--   `orderIso_of_embeddings` upgrades them to an isomorphism.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise628.lean#L110-L114
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise628.lean#L110-L114

import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Definitions.hex_82.hex_d6.Def_Scott1980_Neighborhood_Proposition612
import Definitions.hex_80.hex_b0.Def_Scott1980_Neighborhood_Exercise628
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.isomorphic_of_trianglelefteq_both [Finite D.Element] [Finite E.Element]
    (h₁ : D ⊴ E) (h₂ : E ⊴ D) : D ≅ᴰ E := by sorry
