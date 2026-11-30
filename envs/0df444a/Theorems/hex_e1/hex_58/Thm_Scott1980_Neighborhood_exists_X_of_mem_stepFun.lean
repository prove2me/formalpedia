-- Prove2me | Theorems.hex_e1.hex_58.Thm_Scott1980_Neighborhood_exists_X_of_mem_stepFun
-- name    : Scott1980.Neighborhood.exists_X_of_mem_stepFun
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:58:33.846512+00:00
-- url     : https://prove2.me/theorems/e158950d-2f7a-570e-9a47-fac2f8023069
-- title:
--   Neighborhood: exists X of mem step Fun
-- statement:
--   **Exercise 8.27(b)(3)(b), assembled over a whole `stepFun` list.** Induction on the list `L`
--   using `exists_X_of_mem_step` for the head pair and the inductive hypothesis for the tail, combined
--   via `x.inter_mem` (giving the ambient validity of the intersection "for free", `x.sub`) and
--   `(piD d).mono`/`.inter_right` (self-relation of an intersection of two self-related nbhds).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L770-L792
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L770-L792

import Definitions.hex_d4.hex_22.Def_Scott1980_Neighborhood_Exercise826
import Definitions.hex_fb.hex_5c.Def_Scott1980_Neighborhood_Exercise821
import Definitions.hex_42.hex_84.Def_Scott1980_Neighborhood_Exercise827
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.exists_X_of_mem_stepFun (d : ApproximableMap U U) (x : (funSpace U U).Element)
    (L : List (Set ℚ × Set ℚ)) (hmem : piDApply d (toApproxMap x) ∈ stepFun L) :
    ∃ X, x.mem X ∧ X ⊆ (stepFun L : Set (ApproximableMap U U)) ∧ (piD d).rel X X := by sorry
