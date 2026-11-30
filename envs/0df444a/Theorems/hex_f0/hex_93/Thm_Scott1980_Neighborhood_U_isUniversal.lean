-- Prove2me | Theorems.hex_f0.hex_93.Thm_Scott1980_Neighborhood_U_isUniversal
-- name    : Scott1980.Neighborhood.U_isUniversal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:36:10.894511+00:00
-- url     : https://prove2.me/theorems/f09322ee-3eee-534c-a5bc-648c984eec00
-- title:
--   Neighborhood: U is Universal
-- statement:
--   **`𝒰` is universal** (restating Theorem 8.8(a) in `⊴`-shape).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise817.lean#L181-L184
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise817.lean#L181-L184

import Definitions.hex_9f.hex_6d.Def_Scott1980_Neighborhood_Theorem88a
import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Definitions.hex_82.hex_d6.Def_Scott1980_Neighborhood_Proposition612
import Definitions.hex_34.hex_44.Def_Scott1980_Neighborhood_Theorem69
import Definitions.hex_0e.hex_dc.Def_Scott1980_Neighborhood_Definition89
import Definitions.hex_24.hex_ef.Def_Scott1980_Neighborhood_Exercise812g4
import Definitions.hex_db.hex_fe.Def_Scott1980_Neighborhood_Exercise817
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Subsystem
universe u v w
variable {α : Type u} {β : Type v} {γ : Type w}

theorem Scott1980.Neighborhood.U_isUniversal : IsUniversal.{u} U := by sorry
