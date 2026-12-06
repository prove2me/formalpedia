-- Prove2me | Theorems.hex_f0.hex_aa.Thm_Tile_Construction_FrameZero_ApexSeamRepair_mem_r5InventorySeam_stock_iff
-- name    : Tile.Construction.FrameZero.ApexSeamRepair.mem_r5InventorySeam_stock_iff
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-24T21:33:41.372502+00:00
-- url     : https://prove2.me/theorems/f0aa4a27-d720-406a-8d65-17019eff4d96
-- title:
--   Lemma mem_r5InventorySeam_stock_iff (FrameZero.ApexSeamCatalogProduction)
-- statement:
--   Auxiliary lemma `Tile.Construction.FrameZero.ApexSeamRepair.mem_r5InventorySeam_stock_iff` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.FrameZero.ApexSeamCatalogProduction`). The formal statement is the source declaration verbatim. A definition of the construction and the solutions of several nodes use this lemma, so it is a node and they import it.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/FrameZero/ApexSeamCatalogProduction.lean#L46

import Definitions.hex_54.hex_1f.Def_Tile_Construction_FrameZero_ApexSeamCatalogProduction
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.FrameZero.ApexSeamRepair

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.ProbeTailForkReplacementDesign

theorem mem_r5InventorySeam_stock_iff (t : PhysicalTile 3 String) :
    t ∈ r5InventorySeam.stock ↔
      (t ∈ Tile.Construction.Labels.Inventory.r5Inventory.stock ∧ ¬ Delete6 t) ∨ ∃ j p, j ≠ 2 ∧ t =
          seamFork j p := by sorry

end ApexSeamRepair

end FrameZero

end Construction

end Tile
