-- Prove2me | Theorems.hex_e0.hex_75.Thm_Tile_Construction_Chain_ProbeRegistration_raw_chain_any_admitted
-- name    : Tile.Construction.Chain.ProbeRegistration.raw_chain_any_admitted
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:13:16.862625+00:00
-- url     : https://prove2.me/theorems/e075bb56-c03b-508c-984a-60ba710bbc0b
-- title:
--   Lemma raw_chain_any_admitted (Chain.ProbeRegistration)
-- statement:
--   Auxiliary lemma `Tile.Construction.Chain.ProbeRegistration.raw_chain_any_admitted` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Chain.ProbeRegistration`). Source docstring: **Every CHAIN parent.** A birth whose registered raw parent is any CHAIN role is admitted. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Chain/ProbeRegistration.lean#L422

import Definitions.hex_15.hex_6b.Def_Tile_Construction_Select_SeamLifts
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Chain.ProbeRegistration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Select.SeamLifts

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Chain.ProbeTailRouteChain (Ann walkA walkMovesT exitT exitA chainBlockers)

open Tile.Construction.Prefix.ProbeTailRouteChainReceiver (Node nodeTile nodeInF nodeInW recv chainExitStock exitTileT)

open Tile.Construction.Prefix.ProbeTailRouteChainWire (W spellW launchS)

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Chain.Render (zmD zpD)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

section NewTiles

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositPrefixForeign

end NewTiles

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

theorem raw_chain_any_admitted (raw : RawSkeleton history) {n : Nat} (T : Tower raw n)
    (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (p : history.NonseedOccurrence) (hp : history.rank p < history.rank c)
    (hpar : (raw.parent c).atom.ref = .birth (history.rank p))
    (context : ReceiverContext code) (i : Fin context.chainMoves.length)
    (hs : (prevOf T c hc p hp).source = .receiver context (.chain i)) :
    Admitted raw c (prevOf T c hc) := by sorry

end

end ProbeRegistration

end Chain

end Construction

end Tile
