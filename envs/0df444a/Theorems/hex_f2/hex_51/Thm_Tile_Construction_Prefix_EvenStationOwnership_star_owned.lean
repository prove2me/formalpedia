-- Prove2me | Theorems.hex_f2.hex_51.Thm_Tile_Construction_Prefix_EvenStationOwnership_star_owned
-- name    : Tile.Construction.Prefix.EvenStationOwnership.star_owned
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:03:04.916578+00:00
-- url     : https://prove2.me/theorems/f2514ff3-48ca-590f-8157-e4b66568392b
-- title:
--   Lemma star_owned (Prefix.EvenStationOwnership)
-- statement:
--   Auxiliary lemma `Tile.Construction.Prefix.EvenStationOwnership.star_owned` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Prefix.EvenStationOwnership`). Source docstring: **U* owners of a framed even-station face label.** For `ℓ` a face label of an even station tile in the station namespace, every U* tile presenting `label turn ℓ` on `turnJ turn d0` is one of the U5 owners of `u5_owned`; no new deposit tile presents it. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/EvenStationOwnership.lean#L275

import Definitions.hex_41.hex_8a.Def_Tile_Construction_Orientation_Projection_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenStationOwnership

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedCore (HeadIn Sep Inv InstInv)

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Prefix.EvenStationHeads

open Tile.Construction.Prefix.EvenStationForeign

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (ordinaryHead)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

theorem star_owned (turn : Fin 4) (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Prefix.EvenStation.family.stock) (e : Direction 3) (ℓ : String)
    (hte : t e = some ℓ) (hns : EvenNs ℓ) (d0 : Direction 3) (x : PhysicalTile 3 String)
    (hx : x ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hf : x (turnJ turn d0) = some (Tile.Construction.Frames.Frozen.label turn ℓ)) :
    (∃ y ∈ Tile.Construction.Prefix.EvenStation.family.fibre d0 (some ℓ), x =
        Tile.Construction.Frames.Frozen.tile turn y) ∨
    (HeadIn [doneE] ℓ ∧
      ((∃ y ∈ Tile.Construction.Prefix.Stitch.family.fibre d0 (some ℓ), x =
          Tile.Construction.Frames.Frozen.tile turn y) ∨
       (∃ y ∈ Tile.Construction.Prefix.Lo3PrefixEven.sealFamily.fibre d0 (some ℓ),
          x = Tile.Construction.Frames.Frozen.tile turn y))) ∨
    (x = ordinaryHead false turn ∧ turnJ turn d0 = Tile.Construction.Orientation.Heads.output turn ∧
      ℓ = Tile.Construction.Orientation.Heads.outputLabel false) := by sorry

end EvenStationOwnership

end Prefix

end Construction

end Tile
