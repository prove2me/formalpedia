-- Prove2me | Theorems.hex_ef.hex_16.Thm_Scott1980_Neighborhood_component_embedIntoPow_succ
-- name    : Scott1980.Neighborhood.component_embedIntoPow_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:10:06.016603+00:00
-- url     : https://prove2.me/theorems/ef16bd57-07bf-5e8c-a8ce-294bf369c512
-- title:
--   Neighborhood: component embed Into Pow succ
-- statement:
--   Every coordinate past the head of `⟨x, ⊥, ⊥, …⟩` is `⊥`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise825Embed.lean#L50-L52
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise825Embed.lean#L50-L52

import Definitions.hex_c6.hex_18.Def_Scott1980_Neighborhood_Exercise511
import Definitions.hex_2f.hex_4d.Def_Scott1980_Neighborhood_Exercise618
import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Definitions.hex_5b.hex_bb.Def_Scott1980_Neighborhood_Exercise825Embed
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise511
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.component_embedIntoPow_succ (x : V.Element) (n : ℕ) :
    component ((embedIntoPow V).toElementMap x) (n + 1) = V.bot := by sorry
