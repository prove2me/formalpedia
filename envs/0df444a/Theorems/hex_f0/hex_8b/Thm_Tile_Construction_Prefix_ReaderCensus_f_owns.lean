-- Prove2me | Theorems.hex_f0.hex_8b.Thm_Tile_Construction_Prefix_ReaderCensus_f_owns
-- name    : Tile.Construction.Prefix.ReaderCensus.f_owns
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T11:23:38.898328+00:00
-- url     : https://prove2.me/theorems/f08bf50e-cac3-51d7-b5d7-80ddb84c3c7a
-- title:
--   Lemma f_owns (Prefix.ReaderCensus)
-- statement:
--   Auxiliary lemma `Tile.Construction.Prefix.ReaderCensus.f_owns` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Prefix.ReaderCensus`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/ReaderCensus.lean#L392

import Definitions.hex_62.hex_10.Def_Tile_Construction_Prefix_ReceiverCentre_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReaderCensus

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Labels.Inventory (r5Inventory Fam)

open Tile.Construction.Family.AlphabetPresenter (NoZFace)

open Tile.Construction.Family.AlphabetPresenter.NP (Stem Sep)

theorem f_owns (j k : Fin 4) : Owns j (r5Inventory.family (.f k)) := by sorry

end ReaderCensus

end Prefix

end Construction

end Tile
