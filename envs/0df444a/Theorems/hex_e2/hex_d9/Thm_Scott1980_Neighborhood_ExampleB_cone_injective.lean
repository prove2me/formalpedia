-- Prove2me | Theorems.hex_e2.hex_d9.Thm_Scott1980_Neighborhood_ExampleB_cone_injective
-- name    : Scott1980.Neighborhood.ExampleB.cone_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:42:21.969538+00:00
-- url     : https://prove2.me/theorems/e2d94e85-6c34-5207-aea8-42ea1d56bfb5
-- title:
--   Example B: cone injective
-- statement:
--   **Cones are one-one in the prefix.** `cone σ = cone τ ⟹ σ = τ`: from the two inclusions we get
--   `τ <+: σ` and `σ <+: τ`, and a prefix-antisymmetry (equal lengths) finishes. Used by the approximable
--   maps `B → T` / `B → B` (Examples 2.3, 2.4) to read off the unique generating prefix of a cone.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/ExampleB.lean#L69-L72
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/ExampleB.lean#L69-L72

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Data.List.Infix
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood NeighborhoodSystem

theorem Scott1980.Neighborhood.ExampleB.cone_injective {σ τ : Str} (h : cone σ = cone τ) : σ = τ := by sorry
