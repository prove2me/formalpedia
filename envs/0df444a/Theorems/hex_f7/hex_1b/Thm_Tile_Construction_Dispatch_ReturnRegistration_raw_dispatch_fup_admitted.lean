-- Prove2me | Theorems.hex_f7.hex_1b.Thm_Tile_Construction_Dispatch_ReturnRegistration_raw_dispatch_fup_admitted
-- name    : Tile.Construction.Dispatch.ReturnRegistration.raw_dispatch_fup_admitted
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:16:02.527694+00:00
-- url     : https://prove2.me/theorems/f71bf4c6-6216-4e5e-ad95-4cda1c473cd3
-- title:
--   Lemma raw_dispatch_fup_admitted (Dispatch.ReturnRegistration)
-- statement:
--   Auxiliary lemma `Tile.Construction.Dispatch.ReturnRegistration.raw_dispatch_fup_admitted` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Dispatch.ReturnRegistration`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Dispatch/ReturnRegistration.lean#L1442

import Definitions.hex_15.hex_6b.Def_Tile_Construction_Select_SeamLifts
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Dispatch.ReturnRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts Tile.Construction.Tower.EntryAncestry

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame cbpData cbpStationOrigin EntryRef CbpColumn)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit keyId Occurrence SourcePiece)

open Tile.Construction.Family.SelectKeyedRoute (Port Key Role sourceFaces spell)

open Tile.Construction.Passes.Out.BtermLiftJ (bodyM blockers blockersL P sh headCell)

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Return.KeyedReturnContact (placeMove)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {n : Nat}

theorem raw_dispatch_fup_admitted (raw : RawSkeleton history) {n : Nat} (T : Tower raw n)
    (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (d : Occurrence) (hs : (prevOf T c hc p hp).source = .dispatch d)
    (root : Root) (ph : Fin (root.content.n+1))
    (ex : CbpExit (root.phaseWord ph.val) root.side (root.phaseParity ph.val)
      (root.phaseStart ph.val)) (key : ex.key = root.phaseKey ph.val)
    (source : d.source = .cbpReturn root ph ex key)
    (last : d.index.val+1 = d.source.moves.length) (final : ph.val = root.content.n) :
    Admitted raw c (prevOf T c hc) := by sorry

end

end ReturnRegistration

end Dispatch

end Construction

end Tile
