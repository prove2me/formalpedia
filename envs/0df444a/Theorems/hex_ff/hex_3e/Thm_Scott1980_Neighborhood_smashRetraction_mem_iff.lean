-- Prove2me | Theorems.hex_ff.hex_3e.Thm_Scott1980_Neighborhood_smashRetraction_mem_iff
-- name    : Scott1980.Neighborhood.smashRetraction_mem_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:17:30.96019+00:00
-- url     : https://prove2.me/theorems/ff3ec13a-9ed3-510e-8cc7-a0d7dc834b54
-- title:
--   Neighborhood: smash Retraction mem iff
-- statement:
--   **`smashRetraction`'s closed form.** `smash(z) = z` if neither coordinate is `⊥`; otherwise
--   `smash(z) = ⊥`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example84b.lean#L142-L154
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example84b.lean#L142-L154

import Definitions.hex_f1.hex_29.Def_Scott1980_Neighborhood_Example84
import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_76.hex_4f.Def_Scott1980_Neighborhood_Exercise510
import Definitions.hex_4a.hex_ac.Def_Scott1980_Neighborhood_Example84b
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap ApproximableMap₂
variable {α β : Type*} {D : NeighborhoodSystem α} {E : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.smashRetraction_mem_iff {z : (prod D E).Element} {Z : Set (α ⊕ β)} :
    (smashRetraction.toElementMap z).mem Z ↔
      (prod D E).mem Z ∧
        (Z = (prod D E).master ∨ (z.fst ≠ D.bot ∧ z.snd ≠ E.bot ∧ z.mem Z)) := by sorry
