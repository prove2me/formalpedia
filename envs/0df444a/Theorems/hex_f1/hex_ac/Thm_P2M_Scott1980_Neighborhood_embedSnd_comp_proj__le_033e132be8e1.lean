-- Prove2me | Theorems.hex_f1.hex_ac.Thm_P2M_Scott1980_Neighborhood_embedSnd_comp_proj__le_033e132be8e1
-- name    : P2M_Scott1980_Neighborhood_embedSnd_comp_proj__le_033e132be8e1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:40:51.238116+00:00
-- url     : https://prove2.me/theorems/f1ac1f51-7e67-4889-85ba-d681abaf6f37
-- title:
--   P2 M Scott1980 Neighborhood embed Snd comp proj  le 033e132be8e1: P2 M Scott1980 Neighborhood embed Snd comp proj  le 033e132be8e1
-- statement:
--   The P2 M Scott1980 Neighborhood embed Snd comp proj  le 033e132be8e1 construction uses the P2 M Scott1980 Neighborhood embed Snd comp proj  le 033e132be8e1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise820.lean#L116-L123
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise820.lean#L116-L123

import Definitions.hex_db.hex_fe.Def_Scott1980_Neighborhood_Exercise817
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_6f.hex_07.Def_Scott1980_Neighborhood_Exercise820
import Theorems.hex_18.hex_f1.Thm_Domain_Recursive_REPred_comp
import Theorems.hex_32.hex_59.Thm_Domain_Recursive_RecDecidable_comp
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u v
variable {α : Type u} {β : Type v} (A : NeighborhoodSystem α) (B : NeighborhoodSystem β)

theorem P2M_Scott1980_Neighborhood_embedSnd_comp_proj__le_033e132be8e1 : (embedSnd A B).comp (proj₁ A B) ≤ idMap (prod A B) := by sorry

alias «Scott1980».«Neighborhood».«embedSnd_comp_proj₁_le» := P2M_Scott1980_Neighborhood_embedSnd_comp_proj__le_033e132be8e1
