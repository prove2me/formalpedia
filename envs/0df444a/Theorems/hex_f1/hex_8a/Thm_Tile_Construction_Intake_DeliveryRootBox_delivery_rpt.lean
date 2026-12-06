-- Prove2me | Theorems.hex_f1.hex_8a.Thm_Tile_Construction_Intake_DeliveryRootBox_delivery_rpt
-- name    : Tile.Construction.Intake.DeliveryRootBox.delivery_rpt
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:57:51.305596+00:00
-- url     : https://prove2.me/theorems/f18aa117-aace-5e59-bbd1-7db50ba246b1
-- title:
--   Lemma delivery_rpt (Intake.DeliveryRootBox)
-- statement:
--   Auxiliary lemma `Tile.Construction.Intake.DeliveryRootBox.delivery_rpt` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Intake.DeliveryRootBox`). Source docstring: **The delivery prefix before the arm**: the SELECT continuation and the trunk before the FAN are root-frame points at rows `≤ 17n+195`; the rest is the FAN. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Intake/DeliveryRootBox.lean#L396

import Definitions.hex_95.hex_d5.Def_Tile_Construction_Intake_ProspectiveReceiver_grp
import Definitions.hex_d5.hex_41.Def_Tile_Construction_Intake_DeliveryRootBox
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryRootBox

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Intake.DeliveryMoves

open Tile.Construction.Passes.Out.OutgoingSource (StringMove NativeFrame)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

section Trunk

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece)

open Tile.Construction.Dispatch.Anchor (AnchoredRoot)

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P cellsM headCell)

variable {root : Root} (h : AnchoredRoot code hcode hseed root)

include h

open Tile.Construction.Passes.Fan.Route (routeColumn point headPoints)

end Trunk

section Select

open Tile.Construction.Passes.Out.BtermLiftJ (Pt P cellsM headCell)

variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}
  {cert : Tile.Construction.Passes.Cbp.Adm0.LineageCertificate code hcode hseed G alpha}
      {x : Position 2}
  {u : TileType 2 (GluePort code.Label)}

theorem delivery_rpt (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u)
    (bay : Fin 3) :
    ∀ m ∈ delivery sel bay,
      RPt code sel.root (17 * (sel.root.content.n : ℤ) + 195) m.1 ∨ m ∈ fanMoves sel.root bay := by sorry

end Select

end

end DeliveryRootBox

end Intake

end Construction

end Tile
