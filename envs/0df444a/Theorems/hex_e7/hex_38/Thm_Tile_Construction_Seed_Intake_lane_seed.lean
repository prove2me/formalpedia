-- Prove2me | Theorems.hex_e7.hex_38.Thm_Tile_Construction_Seed_Intake_lane_seed
-- name    : Tile.Construction.Seed.Intake.lane_seed
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T12:16:45.949303+00:00
-- url     : https://prove2.me/theorems/e73886bf-5591-5f05-8959-f0ff5472fe11
-- title:
--   Lemma lane_seed (Seed.Intake)
-- statement:
--   Auxiliary lemma `Tile.Construction.Seed.Intake.lane_seed` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Seed.Intake`). Source docstring: **A lane point of a nonseed block is seed-vacant** unless it is a residue cell of the fed branch word at lane depth `y ≤ 8`. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Seed/Intake.lean#L98

import Definitions.hex_33.hex_9c.Def_Tile_Construction_Seed_Intake
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Seed.Intake

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Model.ServiceInstallLayout (opp rotSide gX gY incoming sideStep)

open Tile.Construction.Chain.RetentionCommit (InCube at_ dirOf)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Seed.LaneVacant (ResCell)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem lane_seed (c : ReceiverContext code)
    (hb : c.receiver ≠ (nativeSeedInput code hseed).origin) (q : Position 3)
    (b0 : -100 ≤ q 0) (b1 : q 0 ≤ 32 * Lz code.tiles.length + 60)
    (b2 : -1 ≤ q 1) (b3 : q 1 ≤ 17 * hz code.tiles.length + 100)
    (b4 : -100 ≤ q 2) (b5 : q 2 ≤ 100)
    (hfed : Fed code hcode hseed c → q 1 ≤ 8 →
      ¬ResCell (fedWord code hcode hseed c) (q 0) (q 1 + 114) (q 2)) :
    (simulator code hcode hseed).seed (c.place q) = none := by sorry

end

end Intake

end Seed

end Construction

end Tile
