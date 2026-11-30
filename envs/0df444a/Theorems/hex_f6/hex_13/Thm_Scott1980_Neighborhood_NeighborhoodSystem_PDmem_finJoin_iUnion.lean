-- Prove2me | Theorems.hex_f6.hex_13.Thm_Scott1980_Neighborhood_NeighborhoodSystem_PDmem_finJoin_iUnion
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.PDmem_finJoin_iUnion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:03:50.293414+00:00
-- url     : https://prove2.me/theorems/f61391bf-f379-551c-b1fc-040a248b1aef
-- title:
--   Neighborhood System: PDmem fin Join i Union
-- statement:
--   **Definition 7.11 — Scott's displayed union form.** For `n ≥ 1`, membership is equivalent to
--   some representatives `X_i ∈ x_i` with `⋃_{i<n} ↓X_i ⊆ W`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition711.lean#L102-L112
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition711.lean#L102-L112

import Definitions.hex_d8.hex_05.Def_Scott1980_Neighborhood_Proposition710
import Mathlib.Tactic
import Definitions.hex_c2.hex_16.Def_Scott1980_Neighborhood_Definition711
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.NeighborhoodSystem.PDmem_finJoin_iUnion {m : ℕ} (xs : Fin (m + 1) → V.Element) {W : Set (Set α)} :
    (V.PDfinJoinSucc xs).mem W ↔
      ∃ (X : Fin (m + 1) → Set α) (_hX : ∀ i, (xs i).mem (X i)),
        V.PowerDomain.mem W ∧
          (⋃ i, V.upSet (X i)) ⊆ W := by sorry
