-- Prove2me | Theorems.hex_f7.hex_c0.Thm_Tile_Construction_Dispatch_OffTrunkArm_dispatch_site_mem
-- name    : Tile.Construction.Dispatch.OffTrunkArm.dispatch_site_mem
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:49:54.823342+00:00
-- url     : https://prove2.me/theorems/f7c09b56-eda6-56f1-90bb-498a073b8f27
-- title:
--   Lemma dispatch_site_mem (Dispatch.OffTrunkArm)
-- statement:
--   Auxiliary lemma `Tile.Construction.Dispatch.OffTrunkArm.dispatch_site_mem` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Dispatch.OffTrunkArm`). Source docstring: **Same-path identity for dispatch (site form).** At every site of `pre sel bay fork` occupied by a registered owner-`x` dispatch occurrence `d`, the occurrence's move is a move of `pre sel bay fork`. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Dispatch/OffTrunkArm.lean#L439

import Definitions.hex_bd.hex_6b.Def_Tile_Construction_Dispatch_SamePath
import Definitions.hex_81.hex_21.Def_Tile_Construction_Intake_DeliveryScriptLocal_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Dispatch.OffTrunkArm

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion EntryRef cbpData NativeFrame StringMove)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Intake.DeliveryMoves (pieceMoves placed delivery)

open Tile.Construction.Dispatch.SamePath (OffTrunk)

open Tile.Construction.Passes.Out.OutgoingLegs (Seg segAt legAt)

open Tile.Construction.Passes.Out.OutgoingEnvelope (At fr)

open Tile.Construction.Passes.Out.OutgoingFrames (ptOf legFrame)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

section Out

open Tile.Construction.Passes.Out.BtermLiftJ

end Out

variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

theorem dispatch_site_mem (cert : LineageCertificate code hcode hseed G alpha)
    {x : Position 2} {u : TileType 2 (GluePort code.Label)}
    (sel : Tile.Construction.Intake.SourceSelection.SourceSelection cert x u) (bay : Fin 3)
        (fork : EntryRef)
    {o : cert.history.NonseedOccurrence}
        {d : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence}
    (hreg : (cert.ancestry.registration o).source = .dispatch d)
    (hsender : d.owner = x) :
    ∀ a ∈ Tile.Construction.Intake.DeliveryPrefixStock.pre sel bay fork, a.1 = d.position →
      (d.position, d.tile) ∈ Tile.Construction.Intake.DeliveryPrefixStock.pre sel bay fork := by sorry

end

end OffTrunkArm

end Dispatch

end Construction

end Tile
