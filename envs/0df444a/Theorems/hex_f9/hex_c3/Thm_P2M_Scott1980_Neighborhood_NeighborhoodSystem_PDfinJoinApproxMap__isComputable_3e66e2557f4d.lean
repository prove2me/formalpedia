-- Prove2me | Theorems.hex_f9.hex_c3.Thm_P2M_Scott1980_Neighborhood_NeighborhoodSystem_PDfinJoinApproxMap__isComputable_3e66e2557f4d
-- name    : P2M_Scott1980_Neighborhood_NeighborhoodSystem_PDfinJoinApproxMap__isComputable_3e66e2557f4d
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:04:39.784626+00:00
-- url     : https://prove2.me/theorems/f9c3eda3-543c-5876-8b4a-6d0b30427b0b
-- title:
--   P2 M Scott1980 Neighborhood Neighborhood System PDfin Join Approx Map  is Computable 3e66e2557f4d: P2 M Scott1980 Neighborhood Neighborhood System PDfin Join Approx Map  is Computable 3e66e2557f4d
-- statement:
--   **Proposition 7.12 — the binary join map is computable.** Two independent singleton tests.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition712.lean#L298-L316
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition712.lean#L298-L316

import Definitions.hex_c2.hex_16.Def_Scott1980_Neighborhood_Definition711
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_d8.hex_05.Def_Scott1980_Neighborhood_Proposition710
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Mathlib.Tactic
import Definitions.hex_44.hex_6d.Def_Scott1980_Neighborhood_Proposition712
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap ApproximableMap₂ Domain.Recursive
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)
variable (P : ComputablePresentation V)

theorem P2M_Scott1980_Neighborhood_NeighborhoodSystem_PDfinJoinApproxMap__isComputable_3e66e2557f4d (cons : ℕ → ℕ) (hconsp : Nat.Primrec cons)
    (hcons : ∀ a b, cons (Nat.pair a b) = 1 ↔ ∃ k, P.X k ⊆ P.X a ∩ P.X b) :
    IsComputableMap (prodPresentation P P)
      (V.PDPresentation P cons hconsp hcons) (finJoinMap_prod (V := V)) := by sorry

alias «Scott1980».«Neighborhood».«NeighborhoodSystem».«PDfinJoinApproxMap₂_isComputable» := P2M_Scott1980_Neighborhood_NeighborhoodSystem_PDfinJoinApproxMap__isComputable_3e66e2557f4d
