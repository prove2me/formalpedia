-- Prove2me | Theorems.hex_e1.hex_40.Thm_Scott1980_Neighborhood_NeighborhoodSystem_le_iInter
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.le_iInter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:30:41.776922+00:00
-- url     : https://prove2.me/theorems/e140550c-1a47-5ae5-b721-9a6eea5ee724
-- title:
--   Neighborhood System: le i Inter
-- statement:
--   `⋂ₙ xₙ` is the **greatest** lower bound: anything approximating all `xₙ` approximates `⋂ₙ xₙ`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem111.lean#L57-L59
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem111.lean#L57-L59

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Order.Monotone.Basic
import Definitions.hex_79.hex_e7.Def_Scott1980_Neighborhood_Theorem111
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.NeighborhoodSystem.le_iInter (x : ℕ → V.Element) (y : V.Element) (h : ∀ n, y ≤ x n) :
    y ≤ V.iInter x := by sorry
