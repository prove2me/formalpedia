-- Prove2me | Theorems.hex_f6.hex_46.Thm_Scott1980_Neighborhood_isoProj_isComputableMap
-- name    : Scott1980.Neighborhood.isoProj_isComputableMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:22:47.755131+00:00
-- url     : https://prove2.me/theorems/f6464848-fe45-5c96-8f75-3a6da4269ce2
-- title:
--   Neighborhood: iso Proj is Computable Map
-- statement:
--   **`isoProj` is computable** relative to `DprimeUCodePresentation P`/`P`: its raw-index relation is
--   `DprimeUCodePresentation`'s `incl_computable` reindexed by `eIdx P` in the second argument.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88n.lean#L136-L145
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88n.lean#L136-L145

import Definitions.hex_1d.hex_26.Def_Scott1980_Neighborhood_Theorem88f
import Definitions.hex_ed.hex_fd.Def_Scott1980_Neighborhood_Theorem88n
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.isoProj_isComputableMap : IsComputableMap (DprimeUCodePresentation P) P (isoProj P) := by sorry
