-- Prove2me | Theorems.hex_f7.hex_61.Thm_Tile_Construction_Passes_Delay_DepositRepairFibres_continuing_tail_fibre
-- name    : Tile.Construction.Passes.Delay.DepositRepairFibres.continuing_tail_fibre
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T18:40:04.095703+00:00
-- url     : https://prove2.me/theorems/f761d2e9-4fac-4f7e-9b2d-0c7ee250e07e
-- title:
--   Lemma continuing_tail_fibre (Passes.Delay.DepositRepairFibres)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Delay.DepositRepairFibres.continuing_tail_fibre` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Delay.DepositRepairFibres`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/DepositRepairFibres.lean#L246

import Definitions.hex_27.hex_c4.Def_Tile_Construction_Passes_Tdn_RouteRegistration_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Delay.DepositRepairFibres

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.DepositProbeTailBoundary

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

theorem continuing_tail_fibre (r : Fin 4) (μ : Mode) (p : Parity) (s : DState)
    (hs : Tile.Construction.Passes.Delay.West.continuing (keyOf s) = true) :
    starInventory.fibre ((Tile.Construction.Family.FrameAction.standard String).rotDir r xp)
      (some (framedQuery (.tail μ p (keyOf s)) r)) =
      {Tile.Construction.Passes.Delay.DepositFBoundary.dlyRenderedTile r
        (Tile.Construction.Passes.Delay.StructuralRouteContinuation.tailForkTile μ p
            (keyOf s))} := by sorry

end DepositRepairFibres

end Delay

end Passes

end Construction

end Tile
