-- Prove2me | Theorems.hex_db.hex_9f.Thm_Tile_Construction_Probe_Contact_lo3_child
-- name    : Tile.Construction.Probe.Contact.lo3_child
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T14:41:19.226281+00:00
-- url     : https://prove2.me/theorems/db9f314b-c7a8-4499-b692-7db661ec2faf
-- title:
--   Lemma lo3_child (Probe.Contact)
-- statement:
--   Auxiliary lemma `Tile.Construction.Probe.Contact.lo3_child` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Probe.Contact`). Source docstring: **Every U* receiver of a framed level-3 LO label across `zp`, with a U5 producer, is an installed station role with input the opposite face.** The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Probe/Contact.lean#L126

import Definitions.hex_35.hex_de.Def_Tile_Construction_Probe_ReceiverEntryParents_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Tile.Construction.Probe.Contact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (xm xp ym yp zm zp)

open Tile.Construction.Probe.TailOwnPlatform (inst)

open Tile.Construction.FrameZero.ProbeTailOwnFibre (turn)

open Tile.Construction.Prefix.ProbeReader (Label labelSpell physicalSpell)

open Tile.Construction.Probe.StationFaces (TS inF IsRS Out)

open Tile.Construction.Probe.ResetFaces (rIn sendFace)

open Tile.Construction.Probe.Receivers (stile rtile ProbeAlt)

open Tile.Construction.Probe.StationChain (NonTerm)

open Tile.Construction.Prefix.ProbeResetLN (Role Port typedFaces)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

theorem lo3_child (j : Fin 4) (p : Bool) (s : Tile.Construction.Prefix.ProbeState.State)
    (y0 : PhysicalTile 3 String)
        (hy0 : y0 ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock)
    (dy : Direction 3)
    (hy0l : y0 dy = some (Tile.Construction.Frames.Frozen.label j
        (labelSpell (.north (.lo p s 3)))))
    (x : PhysicalTile 3 String)
        (hx : x ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hxD : x (turn j zp).opposite =
      some (Tile.Construction.Frames.Frozen.label j (labelSpell (.north (.lo p s 3))))) :
    StationChild j x (turn j zp).opposite := by sorry

end Contact

end Probe

end Construction

end Tile
