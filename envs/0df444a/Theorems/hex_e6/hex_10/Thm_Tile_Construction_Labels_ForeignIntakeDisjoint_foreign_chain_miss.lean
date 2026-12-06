-- Prove2me | Theorems.hex_e6.hex_10.Thm_Tile_Construction_Labels_ForeignIntakeDisjoint_foreign_chain_miss
-- name    : Tile.Construction.Labels.ForeignIntakeDisjoint.foreign_chain_miss
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:08:26.539789+00:00
-- url     : https://prove2.me/theorems/e6107390-2be7-4528-a1b1-944dc3d9d553
-- title:
--   Lemma foreign_chain_miss (Labels.ForeignIntakeDisjoint)
-- statement:
--   Auxiliary lemma `Tile.Construction.Labels.ForeignIntakeDisjoint.foreign_chain_miss` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Labels.ForeignIntakeDisjoint`). Source docstring: An actual foreign outgoing atom cannot coincide with any structural CHAIN script role, using exact source-template membership. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Labels/ForeignIntakeDisjoint.lean#L684

import Definitions.hex_10.hex_0e.Def_Tile_Construction_Passes_Out_OutgoingEnvelope_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Labels.ForeignIntakeDisjoint

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Out.OutgoingEnvelope Tile.Construction.Passes.Out.OutgoingLegs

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

section ActualLane

variable {st : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed st} {raw : RawSkeleton history}
  (ancestry : AuthenticatedAncestry raw) (materials :
      SourceMaterial.AuthenticatedMaterials ancestry)

include materials

omit materials

include materials

theorem foreign_chain_miss (o : history.NonseedOccurrence) (x : Occurrence)
    (hx : (ancestry.registration o).source = .outgoing x)
    (c : ReceiverContext code) (index : Fin c.chainMoves.length)
    (hne : x.owner ≠ c.receiver)
    (hp : (history.placement o).position =
      (ReceiverRole.move (hcode := hcode) (hseed := hseed) (context := c) (.chain index)).1)
    {ρ : Dispatch.Root} {bay : Fin 3} (hO : O_at code hcode hseed ρ bay x) :
    False := by sorry

end ActualLane

end

end ForeignIntakeDisjoint

end Labels

end Construction

end Tile
