-- Prove2me | Theorems.hex_ee.hex_4d.Thm_Tile_Construction_Chain_Registration_walk_entry
-- name    : Tile.Construction.Chain.Registration.walk_entry
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:02:10.060646+00:00
-- url     : https://prove2.me/theorems/ee4d1238-a4eb-573a-9bdb-57075726ab80
-- title:
--   Lemma walk_entry (Chain.Registration)
-- statement:
--   Auxiliary lemma `Tile.Construction.Chain.Registration.walk_entry` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Chain.Registration`). Source docstring: The input face of every actual walk occurrence is blocked. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Chain/Registration.lean#L174

import Definitions.hex_22.hex_99.Def_Tile_Construction_Chain_TemplatesAll_part2_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Chain.Registration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Chain.ProbeTailRouteChain (Ann walkA walkMovesT exitT exitA WalkRel NodeRel EntryBlocked chainBlockers routeA pmA)

open Tile.Construction.Prefix.ProbeTailRouteChainReceiver (Node nodeTile nodeInF nodeInW recv chainExitStock exitTileT)

open Tile.Construction.Prefix.ProbeTailRouteChainWire (W spellW)

open Tile.Construction.Family.OwnedFrame (turnJ)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

theorem walk_entry (n m : ℕ) (k : ℕ) (hk : k < (walkA n m).length) :
    nbr ((walkA n m)[k]).pos (nodeInF ((walkA n m)[k]).node) ∈ chainBlockers n m ∨
      nbr ((walkA n m)[k]).pos (nodeInF ((walkA n m)[k]).node) ∈
        ((walkA n m).take k).map Ann.pos := by sorry

end

end Registration

end Chain

end Construction

end Tile
