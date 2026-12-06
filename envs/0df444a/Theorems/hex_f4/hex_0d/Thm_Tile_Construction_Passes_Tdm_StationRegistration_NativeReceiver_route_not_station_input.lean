-- Prove2me | Theorems.hex_f4.hex_0d.Thm_Tile_Construction_Passes_Tdm_StationRegistration_NativeReceiver_route_not_station_input
-- name    : Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.route_not_station_input
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T18:06:32.816009+00:00
-- url     : https://prove2.me/theorems/f40da97b-0b88-59cd-8981-a86c64c57d58
-- title:
--   Lemma route_not_station_input (Passes.Tdm.StationRegistration)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Tdm.StationRegistration.NativeReceiver.route_not_station_input` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Tdm.StationRegistration`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Tdm/StationRegistration.lean#L845

import Definitions.hex_27.hex_c4.Def_Tile_Construction_Passes_Tdn_RouteRegistration_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.StationRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

namespace StationNamespace

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

open Tile.Construction.Family.ProbeTailOwnForeign (drpStems q6dStems)

open Tile.Construction.Passes.Tdm.StationHeadGrammar (SepL StemInL)

namespace Z10B

end Z10B

end StationNamespace

namespace NativeReceiver

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

open Tile.Construction.Passes.Lift.Lift1J (LL Ent relabel inLab)

open Tile.Construction.Passes.Tdn.StructJ (GLab tag entsN)

open Tile.Construction.Passes.Tdm.LabelDir (spellGM setP)

open Tile.Construction.Passes.Tdm.StationRef (strTileM)

open Tile.Construction.Probe.SpellFaithful3 (CanonN NSN)

open Tile.Construction.Passes.Tdm.SpellInj (castP)

open Tile.Construction.Passes.Tdn.RouteJ (EntR eT eLo eW eH allE inLabR roleTileL luE)

open Tile.Construction.Probe.SpellFaithful3 (tagsN codeG Shp)

open Tile.Construction.Passes.Delay.SpellFaithful2 (codeT)

theorem route_not_station_input (jm jr : Tile.Construction.Passes.Tdm.Core.Pass)
    (mu nu p b pr : Bool) (en : Ent) (hen : en ∈ entsN p b)
    (er : EntR) (her : er ∈ actualE) :
    spellGM jm mu (tag 0 p b (inLab en)) ≠ Tile.Construction.Passes.Tdm.RouteRef.spellTM jr nu pr
        (inLabR er) := by sorry

end NativeReceiver

end StationRegistration

end Tdm

end Passes

end Construction

end Tile
