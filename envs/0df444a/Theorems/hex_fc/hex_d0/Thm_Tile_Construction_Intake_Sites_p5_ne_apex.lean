-- Prove2me | Theorems.hex_fc.hex_d0.Thm_Tile_Construction_Intake_Sites_p5_ne_apex
-- name    : Tile.Construction.Intake.Sites.p5_ne_apex
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:41:47.453284+00:00
-- url     : https://prove2.me/theorems/fcd0a80c-f5cf-5e5a-a901-4b0577640706
-- title:
--   Lemma p5_ne_apex (Intake.Sites)
-- statement:
--   Auxiliary lemma `Tile.Construction.Intake.Sites.p5_ne_apex` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Intake.Sites`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Intake/Sites.lean#L369

import Definitions.hex_36.hex_41.Def_Tile_Construction_Intake_Sites
import Definitions.hex_ce.hex_26.Def_Tile_Construction_Native_ProbeTailLawU
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Intake.Sites

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Progress.CaseHeadNoClaim

open Tile.Construction.Model.ServiceInstallLayout (opp)

open Tile.Construction.Chain.RetentionHome (Lz hz)

open Tile.Construction.Native.ProbeTailLawU (refP5)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

section Apex

open Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Return.RetNativeJ

open Tile.Construction.Return.Generated

open Tile.Construction.Return.WinnerReturnForced

open Tile.Construction.Prefix.ReaderRetFrame (retBase)

end Apex

theorem p5_ne_apex (c : ReceiverContext code) {r : ReceiverRole hcode hseed c}
    (hr : r ∈ p5Roles hcode hseed c) (k : Fin 55) :
    r.move.1 ≠ (ReceiverRole.apex k : ReceiverRole hcode hseed c).move.1 := by sorry

end

end Sites

end Intake

end Construction

end Tile
