-- Prove2me | Theorems.hex_df.hex_f0.Thm_Tile_Construction_Orientation_EvenSplice_tile_mem
-- name    : Tile.Construction.Orientation.EvenSplice.tile_mem
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T18:31:10.219068+00:00
-- url     : https://prove2.me/theorems/dff02e53-1ee9-54b8-8188-10cd4bb4d6b1
-- title:
--   Lemma tile_mem (Orientation.EvenSplice)
-- statement:
--   Auxiliary lemma `Tile.Construction.Orientation.EvenSplice.tile_mem` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Orientation.EvenSplice`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/EvenSplice.lean#L121

import Definitions.hex_41.hex_8a.Def_Tile_Construction_Orientation_Projection_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Orientation.EvenSplice

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock nonblank)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem tile_mem (s : Src) : tileRaw s ∈ nonblankStock := by sorry

end EvenSplice

end Orientation

end Construction

end Tile
