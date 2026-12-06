-- Prove2me | Theorems.hex_f2.hex_d9.Thm_Tile_Construction_Family_OwnedFamGroupB_stitch_sep_odd
-- name    : Tile.Construction.Family.OwnedFamGroupB.stitch_sep_odd
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T03:48:54.012262+00:00
-- url     : https://prove2.me/theorems/f2d9c89b-48d3-5659-8a3a-23105323c242
-- title:
--   Lemma stitch_sep_odd (Family.OwnedFamGroupB)
-- statement:
--   Auxiliary lemma `Tile.Construction.Family.OwnedFamGroupB.stitch_sep_odd` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Family.OwnedFamGroupB`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/OwnedFamGroupB.lean#L283

import Definitions.hex_f8.hex_9b.Def_Tile_Construction_Family_ProbeTailFSourceExclusion_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamGroupB

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

section Seed

open Tile.Construction.Family.Seed

end Seed

section Stitch

open Tile.Construction.Prefix.Stitch

end Stitch

theorem stitch_sep_odd : ∀ p ∈ stitchStems, Sep p HOdd := by sorry

end OwnedFamGroupB

end Family

end Construction

end Tile
