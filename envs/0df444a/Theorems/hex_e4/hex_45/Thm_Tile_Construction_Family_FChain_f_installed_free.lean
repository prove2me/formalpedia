-- Prove2me | Theorems.hex_e4.hex_45.Thm_Tile_Construction_Family_FChain_f_installed_free
-- name    : Tile.Construction.Family.FChain.f_installed_free
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T06:55:25.377535+00:00
-- url     : https://prove2.me/theorems/e445502d-9f42-40ed-9864-49f99571cb36
-- title:
--   Lemma f_installed_free (Family.FChainFree)
-- statement:
--   Auxiliary lemma `Tile.Construction.Family.FChain.f_installed_free` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Family.FChainFree`). Source docstring: **The installed (seam-repaired) family `.f j` is free of the private CHAIN heads.** The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/FChainFree.lean#L81

import Definitions.hex_c9.hex_01.Def_Tile_Construction_Family_ProbeTailChainPrivateClass
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Family.FChain

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Family.F0TaggedCore

open Tile.Construction.Family.OwnedCore

theorem f_installed_free (j : Fin 4) :
    Free (HeadIn Tile.Construction.Family.ProbeTailChainPrivateClass.chainHeads)
        (InstInv.family (.f j)) := by sorry

end FChain

end Family

end Construction

end Tile
