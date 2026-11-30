-- Prove2me | Theorems.hex_fe.hex_0f.Thm_Scott1980_Neighborhood_Trianglelefteq_elementEmbedding
-- name    : Scott1980.Neighborhood.Trianglelefteq.elementEmbedding
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:40:56.928662+00:00
-- url     : https://prove2.me/theorems/fe0f6462-e9b6-5293-b3d4-5c9397667bf5
-- title:
--   Trianglelefteq: element Embedding
-- statement:
--   **`D ⊴ E` yields an order embedding `|D| ↪o |E|`.** Unfold `⊴` to an iso `|D| ≅o |D'|` onto a
--   subdomain `D' ◁ E`, turn `D' ◁ E` into Proposition 6.12's projection pair, and compose its
--   injection embedding with the iso. Choice-free.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise628.lean#L81-L85
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise628.lean#L81-L85

import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Definitions.hex_82.hex_d6.Def_Scott1980_Neighborhood_Proposition612
import Definitions.hex_80.hex_b0.Def_Scott1980_Neighborhood_Exercise628
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.Trianglelefteq.elementEmbedding (h : D ⊴ E) :
    Nonempty (D.Element ↪o E.Element) := by sorry
