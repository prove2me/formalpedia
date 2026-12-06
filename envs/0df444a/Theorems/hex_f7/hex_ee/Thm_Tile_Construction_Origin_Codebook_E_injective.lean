-- Prove2me | Theorems.hex_f7.hex_ee.Thm_Tile_Construction_Origin_Codebook_E_injective
-- name    : Tile.Construction.Origin.Codebook.E_injective
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:13:05.148728+00:00
-- url     : https://prove2.me/theorems/f7ee3983-f507-5f0d-a626-953cf7cada07
-- title:
--   Lemma E_injective (Origin.Codebook)
-- statement:
--   Auxiliary lemma `Tile.Construction.Origin.Codebook.E_injective` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Origin.Codebook`). Source docstring: **The extended codebook is injective.** The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Origin/Codebook.lean#L603

import Definitions.hex_1f.hex_b9.Def_Tile_Construction_Origin_Codebook
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Origin.Codebook

open Lean Elab Meta

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.IndexTree Tile.Checker.TreeStock

open Tile.Construction.Family.OriginELabelBase (labelAt)

open Tile.Construction.Origin.LabelChars

theorem E_injective (c d : Nat) (hc : c < 18125) (hd : d < 18125) (h : E c = E d) : c = d := by sorry

end Codebook

end Origin

end Construction

end Tile
