-- Prove2me | Theorems.hex_e6.hex_02.Thm_Scott1980_Neighborhood_PFmap_rel_fin
-- name    : Scott1980.Neighborhood.PFmap_rel_fin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:42:39.5899+00:00
-- url     : https://prove2.me/theorems/e602663d-ce59-5096-b612-d231334e4e72
-- title:
--   Neighborhood: PFmap rel fin
-- statement:
--   **Exercise 7.19 — Scott's displayed formula.** On generators (finite lists of down-sets)
--   `(ℙf).rel (⋃_{X∈L₁} ↓X) (⋃_{Y∈L₂} ↓Y) ↔ ∀ X ∈ L₁, ∃ Y ∈ L₂, X f Y`, exactly Scott's
--   `∀ i < n ∃ j < m. Xᵢ f Yⱼ`. (`→` reads off the generators `Xᵢ`; `←` extends to all members by `mono`
--   and downward closure of the target.)
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise719.lean#L148-L165
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise719.lean#L148-L165

import Definitions.hex_d8.hex_05.Def_Scott1980_Neighborhood_Proposition710
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_8e.hex_2f.Def_Scott1980_Neighborhood_Exercise719
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*}
variable {V : NeighborhoodSystem α} {W : NeighborhoodSystem β} {U : NeighborhoodSystem γ}

theorem Scott1980.Neighborhood.PFmap_rel_fin (f : ApproximableMap V W) {L₁ : List (Set α)} {L₂ : List (Set β)}
    (hL₁ : ∀ X ∈ L₁, V.mem X) (hL₂ : ∀ Y ∈ L₂, W.mem Y) :
    (PFmap f).rel (⋃ X ∈ L₁, V.upSet X) (⋃ Y ∈ L₂, W.upSet Y)
      ↔ ∀ X ∈ L₁, ∃ Y ∈ L₂, f.rel X Y := by sorry
