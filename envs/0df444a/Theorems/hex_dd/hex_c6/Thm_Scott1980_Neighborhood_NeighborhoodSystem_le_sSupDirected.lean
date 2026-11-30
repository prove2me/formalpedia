-- Prove2me | Theorems.hex_dd.hex_c6.Thm_Scott1980_Neighborhood_NeighborhoodSystem_le_sSupDirected
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.le_sSupDirected
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:18:06.936226+00:00
-- url     : https://prove2.me/theorems/ddc6d212-23c2-5545-9c56-4f1db6e6b5d7
-- title:
--   Neighborhood System: le s Sup Directed
-- statement:
--   Each member of a directed family approximates the directed union.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Approximable.lean#L73-L76
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Approximable.lean#L73-L76

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic.Set
import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α β γ δ : Type*}
open Scott1980.Neighborhood.NeighborhoodSystem

theorem Scott1980.Neighborhood.NeighborhoodSystem.le_sSupDirected (V : NeighborhoodSystem α) (S : Set V.Element) (hne : S.Nonempty)
    (hdir : ∀ a ∈ S, ∀ b ∈ S, ∃ c ∈ S, a ≤ c ∧ b ≤ c) {a : V.Element} (ha : a ∈ S) :
    a ≤ V.sSupDirected S hne hdir := by sorry
