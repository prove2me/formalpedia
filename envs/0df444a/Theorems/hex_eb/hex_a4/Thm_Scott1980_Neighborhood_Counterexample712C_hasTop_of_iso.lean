-- Prove2me | Theorems.hex_eb.hex_a4.Thm_Scott1980_Neighborhood_Counterexample712C_hasTop_of_iso
-- name    : Scott1980.Neighborhood.Counterexample712C.hasTop_of_iso
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:47:41.417618+00:00
-- url     : https://prove2.me/theorems/eba46336-7591-553b-963c-0c34d2b8508d
-- title:
--   Counterexample712 C: has Top of iso
-- statement:
--   **`HasTop` transports across domain isomorphisms.** An order-iso `|D| ≃o |D'|` carries the
--   greatest element of `|D'|` to that of `|D|`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition712.lean#L360-L365
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition712.lean#L360-L365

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
open Scott1980.Neighborhood.Counterexample712C
open NeighborhoodSystem
variable {γ δ : Type*}

theorem Scott1980.Neighborhood.Counterexample712C.hasTop_of_iso {D : NeighborhoodSystem γ} {D' : NeighborhoodSystem δ}
    (e : D.Element ≃o D'.Element) (h : HasTop D') : HasTop D := by sorry
