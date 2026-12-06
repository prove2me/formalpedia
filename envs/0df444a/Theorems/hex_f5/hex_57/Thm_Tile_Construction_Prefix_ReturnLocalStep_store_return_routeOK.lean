-- Prove2me | Theorems.hex_f5.hex_57.Thm_Tile_Construction_Prefix_ReturnLocalStep_store_return_routeOK
-- name    : Tile.Construction.Prefix.ReturnLocalStep.store_return_routeOK
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T06:48:33.722717+00:00
-- url     : https://prove2.me/theorems/f557382b-e8be-440f-aaac-02b21f43a539
-- title:
--   Lemma store_return_routeOK (Prefix.ReturnLocalStep)
-- statement:
--   Auxiliary lemma `Tile.Construction.Prefix.ReturnLocalStep.store_return_routeOK` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Prefix.ReturnLocalStep`). Source docstring: One hasTail split gives the whole source store-to-return-to-LO continuation. The tail branch includes all30 double cells and both entrance seams; the direct branch enters native return immediately. The patched LO remains the endpoint. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/ReturnLocalStep.lean#L228

import Definitions.hex_e1.hex_01.Def_Tile_Construction_Prefix_DoubleScheduleCore
import Definitions.hex_70.hex_ae.Def_Tile_Construction_Prefix_ReturnOrder
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Prefix.ReturnLocalStep

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.ReturnPath Tile.Construction.Prefix.ReturnFaces

open Tile.Construction.Prefix.ReturnReceiver

open Tile.Construction.Prefix.ReturnPath Tile.Construction.Prefix.ReturnFaces

open Tile.Construction.Prefix.ReturnOrder

open Tile.Construction.Prefix.StoreRoute Tile.Construction.Prefix.StoreSchedule

open Tile.Construction.Prefix.StoreExit Tile.Construction.Prefix.DoubleSchedule

open Tile.Construction.Prefix.DoubleComposition

open Tile.Construction.Prefix.ReturnSchedule

theorem store_return_routeOK (S : System 3 Label)
    (hstock : S.tileSet=Tile.Construction.Prefix.OddFamily.stationFamily.stock)
    (s : State) (b final : Bool) (hstrength : ∀ l,0 < S.glue.strength l) :
    RouteOK S (canonicalIndex S.tileSet)
      (insert (readerPos b .branchLow) (entryOccupied b final))
      (storePrefix s b ++ terminalCell s b .returnPort ::
        ((if hasTail s then List.ofFn (doubleCell s b) else []) ++ List.ofFn (move s b))) := by sorry

end ReturnLocalStep

end Prefix

end Construction

end Tile
