-- Prove2me | Theorems.hex_ec.hex_38.Thm_Scott1980_Neighborhood_atomUEmpty_eq_one_iff_genAtom
-- name    : Scott1980.Neighborhood.atomUEmpty_eq_one_iff_genAtom
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:57:17.700237+00:00
-- url     : https://prove2.me/theorems/ec38914c-3c49-5503-954c-3679418a3666
-- title:
--   Neighborhood: atom UEmpty eq one iff gen Atom
-- statement:
--   **`atomUEmpty` reads off `genAtom`'s own emptiness**, via `genAtom_atomUCode`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L446-L448
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L446-L448

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.atomUEmpty_eq_one_iff_genAtom (n k : ℕ) :
    atomUEmpty P n k = 1 ↔ genAtom (idxSet (e P)) Set.univ (deltaOf k) n = ∅ := by sorry
