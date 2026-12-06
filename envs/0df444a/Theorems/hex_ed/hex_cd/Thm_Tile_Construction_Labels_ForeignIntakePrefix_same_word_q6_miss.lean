-- Prove2me | Theorems.hex_ed.hex_cd.Thm_Tile_Construction_Labels_ForeignIntakePrefix_same_word_q6_miss
-- name    : Tile.Construction.Labels.ForeignIntakePrefix.same_word_q6_miss
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T12:28:57.243267+00:00
-- url     : https://prove2.me/theorems/edcd5aab-4270-5d8f-bcb9-458e3ac5d2dc
-- title:
--   Lemma same_word_q6_miss (Labels.ForeignIntakePrefix)
-- statement:
--   Auxiliary lemma `Tile.Construction.Labels.ForeignIntakePrefix.same_word_q6_miss` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Labels.ForeignIntakePrefix`). Source docstring: Exact same-word final TDN and actual odd Q6 share no position. The comparison covers guards and ports as well as ordinary lane positions. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Labels/ForeignIntakePrefix.lean#L174

import Definitions.hex_df.hex_da.Def_Tile_Construction_Prefix_Source
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Labels.ForeignIntakePrefix

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Out.OutgoingLegs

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

section History

variable {st : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed st} {raw : RawSkeleton history}
  (ancestry : AuthenticatedAncestry raw)

end History

theorem same_word_q6_miss (c : ReceiverContext code) (x : Occurrence)
    (column : Fin c.original.bits.length) (index : Fin (c.q6Moves column).length)
    (hkind : x.source.context.kind=.tdn 11 false)
    (hword : x.source.context.word.bits=c.original.bits)
    (hframe : x.frame.shift (Tile.Checker.TreeStock.pos 0 17 (-7))=c.firstFrame)
    (hpoint : x.position=(ReceiverRole.move (hcode := hcode) (hseed := hseed)
      (context := c) (.q6 column index)).1) : False := by sorry

end

end ForeignIntakePrefix

end Labels

end Construction

end Tile
