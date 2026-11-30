-- Prove2me | Theorems.hex_fd.hex_ad.Thm_Scott1980_Neighborhood_NeighborhoodSystem_isOpen_iff_upper_basic
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.isOpen_iff_upper_basic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:45:00.248264+00:00
-- url     : https://prove2.me/theorems/fdade134-a4ef-4902-84cf-d518072a037e
-- title:
--   Neighborhood System: is Open iff upper basic
-- statement:
--   **Exercise 1.22 (characterization of open sets).** A subset `𝒰 ⊆ |𝒟|` is open iff
--   (i) it is upward closed under `⊑`, and (ii) every point of `𝒰` has a basic neighbourhood `[X]`
--   (`X ∈ x`) contained in `𝒰`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise122.lean#L119-L127
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise122.lean#L119-L127

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Topology.Inseparable
import Definitions.hex_16.hex_43.Def_Scott1980_Neighborhood_Exercise122
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.NeighborhoodSystem.isOpen_iff_upper_basic (U : Set V.Element) :
    IsOpen U ↔
      (∀ ⦃x y : V.Element⦄, x ∈ U → x ≤ y → y ∈ U) ∧
        (∀ x ∈ U, ∃ X, x.mem X ∧ V.basicOpen X ⊆ U) := by sorry
