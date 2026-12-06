-- Prove2me | Theorems.hex_f6.hex_98.Thm_Tile_Construction_Transport_SenderCommit_take_commit
-- name    : Tile.Construction.Transport.SenderCommit.take_commit
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T17:46:37.119346+00:00
-- url     : https://prove2.me/theorems/f698e17a-3e98-56e7-9bea-059d2ddbc54a
-- title:
--   Lemma take_commit (Transport.SenderCommit)
-- statement:
--   Auxiliary lemma `Tile.Construction.Transport.SenderCommit.take_commit` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Transport.SenderCommit`). Source docstring: **CommitAssembly.** A registered semantic TAKE station whose word encodes the row `(p, s)` gives an exact prime witness in the final assembly at its receiver's block, with target the positional candidate of the TAKE's site `k`, every cell placed by a raw ancestor of the TAKE. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Transport/SenderCommit.lean#L111

import Definitions.hex_0f.hex_cc.Def_Tile_Construction_Transport_SenderCommit
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Transport.SenderCommit

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (bindingSet)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent Tile.Construction.Invariant.SourceAncestry

open Tile.Construction.Prefix.DecoderWitness Tile.Construction.Transport.WitnessTransport

open Tile.Construction.Select.PrefixEffect (EffectPath OutputPath namedTakeB)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

theorem take_commit (ancestry : AuthenticatedAncestry raw) {take : history.NonseedOccurrence}
    {role : SelectStationRole}
        {choice : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef}
    (hreg : (ancestry.registration take).source = .selectStation role choice) (htake : role.IsTake)
    (hodd : role.odd = false) {p : Nat} {s : Fin 4}
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode
        (Tile.Construction.Model.Scale.widths code.tiles.length).1
      role.word.bits p s) :
    ∃ context : ReceiverContext code,
      role.word = context.selectWord ∧ role.side = context.selectSide ∧
      role.frame = context.selectFrame hcode hseed ∧
      ∃ (k : Nat) (_hk : k < Tile.Construction.Select.Sites.siteCount code.tiles.length)
        (t : TileType 2 (GluePort code.Label)),
        role.column.val =
          Tile.Construction.Select.Sites.siteBit code.tiles.length
              (Tile.Construction.Model.Scale.widths code.tiles.length).1 k ∧
        Tile.Construction.Select.Sites.cand code code.tiles.length (2 + context.side) k = some t ∧
        t ∈ bindingSet code hcode (Tile.Construction.Select.CarriedWordSelection.recTile code p
            hEnc.1)
          (Tile.Construction.Select.CarriedWordSelection.segDir s) ∧
        ∃ w : ExactDecoderWitness code hcode hseed finish context.receiver t,
            Backed raw take w := by sorry

end

end SenderCommit

end Transport

end Construction

end Tile
