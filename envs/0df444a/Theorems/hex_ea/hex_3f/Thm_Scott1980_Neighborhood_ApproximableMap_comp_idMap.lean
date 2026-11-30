-- Prove2me | Theorems.hex_ea.hex_3f.Thm_Scott1980_Neighborhood_ApproximableMap_comp_idMap
-- name    : Scott1980.Neighborhood.ApproximableMap.comp_idMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:58:28.953039+00:00
-- url     : https://prove2.me/theorems/ea3f469c-c103-5002-9f1a-36151afa4760
-- title:
--   Approximable Map: comp id Map
-- statement:
--   **Theorem 2.5 — right identity law.** `f ∘ I_{D₀} = f`. (`→`: a witness `X ⊆ Y` sharpens the
--   input of `f` by `f.mono`; `←`: take `Y = X`.)
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Approximable.lean#L237-L244
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Approximable.lean#L237-L244

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic.Set
import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α β γ δ : Type*}
open Scott1980.Neighborhood.ApproximableMap
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β} {V₂ : NeighborhoodSystem γ}

theorem Scott1980.Neighborhood.ApproximableMap.comp_idMap (f : ApproximableMap V₀ V₁) : f.comp (idMap V₀) = f := by sorry
