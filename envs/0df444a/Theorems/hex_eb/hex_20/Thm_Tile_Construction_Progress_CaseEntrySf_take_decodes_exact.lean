-- Prove2me | Theorems.hex_eb.hex_20.Thm_Tile_Construction_Progress_CaseEntrySf_take_decodes_exact
-- name    : Tile.Construction.Progress.CaseEntrySf.take_decodes_exact
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:42:21.006572+00:00
-- url     : https://prove2.me/theorems/eb20f5bb-42f6-49ef-9a54-70d0c0121ddb
-- title:
--   Lemma take_decodes_exact (Progress.CaseEntrySf)
-- statement:
--   Auxiliary lemma `Tile.Construction.Progress.CaseEntrySf.take_decodes_exact` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Progress.CaseEntrySf`). Source docstring: **Exact decode of a prospective SELECT** (`ScriptDecodesExact`, ∀-context form): a receiver context whose input encodes a SELECT row, an even TAKE station of its native SELECT at site `k` with positional candidate `t`, and any raw assembly holding the claim, the TAKE tile and the PASS tiles of every earlier site: the receiver decodes to `t`. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Progress/CaseEntrySf.lean#L647

import Definitions.hex_d4.hex_0d.Def_Tile_Construction_Progress_CaseEntrySf_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Progress.CaseEntrySf

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Encoding.SideEncoder

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Progress.CaseEntry

open Tile.Construction.Progress.CaseHeadNoClaim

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

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}

theorem take_decodes_exact (context : ReceiverContext code) {p : Nat} {s : Fin 4}
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode
        (Tile.Construction.Model.Scale.widths code.tiles.length).1
      context.original.bits p s)
    (take : SelectStationRole) (hrole : Tile.Construction.Progress.CaseEntry.ScriptRole hcode hseed
        context take)
    (htake : take.IsTake) (k : Nat) (hk : k < Tile.Construction.Select.Sites.siteCount
        code.tiles.length)
    (hcol : take.column.val =
      Tile.Construction.Select.Sites.siteBit code.tiles.length
          (Tile.Construction.Model.Scale.widths code.tiles.length).1 k)
    (t : TileType 2 (GluePort code.Label))
    (hcand : Tile.Construction.Select.Sites.cand code code.tiles.length (2 + context.side) k =
        some t)
    (X : RawAssembly 3 (GluePort String))
    (hclaim : X (context.centre hcode hseed) = some context.claimTile)
    (htakeX : X take.position = some take.tile)
    (hpassX : ∀ j, j < k → ∀ (hlt : Tile.Construction.Select.Sites.siteBit code.tiles.length
        (Tile.Construction.Model.Scale.widths code.tiles.length).1 j < take.column.val)
      (h8 : 8 < ((Tile.Construction.Passes.Out.OutgoingSource.cbpData take.side take.odd).slots
        (prefixColumn take _ hlt).row.b (prefixColumn take _ hlt).row.bp).length),
      X (prefixStation take _ hlt ⟨8, h8⟩).position =
        some (prefixStation take _ hlt ⟨8, h8⟩).tile) :
    (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice X
        context.receiver =
      some t := by sorry

end

end CaseEntrySf

end Progress

end Construction

end Tile
