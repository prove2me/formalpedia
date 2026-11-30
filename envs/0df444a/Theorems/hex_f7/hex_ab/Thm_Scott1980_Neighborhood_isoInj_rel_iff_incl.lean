-- Prove2me | Theorems.hex_f7.hex_ab.Thm_Scott1980_Neighborhood_isoInj_rel_iff_incl
-- name    : Scott1980.Neighborhood.isoInj_rel_iff_incl
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:22:19.692982+00:00
-- url     : https://prove2.me/theorems/f7ab4ddf-fa09-566c-89d7-8a8b488942b3
-- title:
--   Neighborhood: iso Inj rel iff incl
-- statement:
--   **`isoInj`'s relation at raw indices reduces to a single reindexed inclusion.** `n := b` is always
--   a valid witness (`Yc P b = Yc P b`), and any *other* witness `n` with `Yc P b = Yc P n` forces
--   `e P b = e P n` (`embed_eq_iff_raw_code`), so it gives no new information.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88n.lean#L89-L98
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88n.lean#L89-L98

import Definitions.hex_1d.hex_26.Def_Scott1980_Neighborhood_Theorem88f
import Definitions.hex_ed.hex_fd.Def_Scott1980_Neighborhood_Theorem88n
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.isoInj_rel_iff_incl {a b : ℕ} :
    (isoInj P).rel (P.X a) (Yc P b) ↔ P.X a ⊆ P.X (eIdx P b) := by sorry
