-- Prove2me | Theorems.hex_ee.hex_0d.Thm_Tile_Construction_Progress_CaseHeadNoClaimClosed_caseHeadNoClaim
-- name    : Tile.Construction.Progress.CaseHeadNoClaimClosed.caseHeadNoClaim
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T18:01:13.115984+00:00
-- url     : https://prove2.me/theorems/ee0d793c-eb5f-5eae-a99f-1a60c0b7dac9
-- title:
--   Lemma caseHeadNoClaim (Progress.CaseHeadNoClaimClosed)
-- statement:
--   Auxiliary lemma `Tile.Construction.Progress.CaseHeadNoClaimClosed.caseHeadNoClaim` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Progress.CaseHeadNoClaimClosed`). Source docstring: The actual HEAD/no-claim case, with no remaining intake or exporter premises and the original simulator and prime representation unchanged. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Progress/CaseHeadNoClaimClosed.lean#L26

import Definitions.hex_80.hex_36.Def_Tile_Construction_Progress_ContextUnique_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Progress.CaseHeadNoClaimClosed

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem caseHeadNoClaim (h1 : code.temperature=1) :
    Tile.Construction.Progress.FiniteEnvelope.CaseHeadNoClaim code hcode hseed := by sorry

end CaseHeadNoClaimClosed

end Progress

end Construction

end Tile
