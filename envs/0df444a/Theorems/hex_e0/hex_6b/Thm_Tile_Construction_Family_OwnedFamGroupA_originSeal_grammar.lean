-- Prove2me | Theorems.hex_e0.hex_6b.Thm_Tile_Construction_Family_OwnedFamGroupA_originSeal_grammar
-- name    : Tile.Construction.Family.OwnedFamGroupA.originSeal_grammar
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T04:46:58.971052+00:00
-- url     : https://prove2.me/theorems/e06bad5f-2fda-56dd-acac-1aeb09cce873
-- title:
--   Lemma originSeal_grammar (Family.OwnedFamGroupA)
-- statement:
--   Auxiliary lemma `Tile.Construction.Family.OwnedFamGroupA.originSeal_grammar` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Family.OwnedFamGroupA`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/OwnedFamGroupA.lean#L309

import Definitions.hex_f8.hex_9b.Def_Tile_Construction_Family_ProbeTailFSourceExclusion_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Family.OwnedFamGroupA

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

section Fan

open Tile.Construction.Passes.Fan.Core Tile.Construction.Passes.Fan.Spelling

end Fan

theorem originSeal_grammar (j : Fin 4) :
    StemGrammar originSealStems (Inv.family (.originSeal j)) := by sorry

end OwnedFamGroupA

end Family

end Construction

end Tile
