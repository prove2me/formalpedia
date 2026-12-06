-- Prove2me | Theorems.hex_e7.hex_59.Thm_Tile_Construction_Travel_AdjacentConsistent_adjacent_sameleg_travel_positions_disjoint
-- name    : Tile.Construction.Travel.AdjacentConsistent.adjacent_sameleg_travel_positions_disjoint
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:53:46.128871+00:00
-- url     : https://prove2.me/theorems/e759812d-8fc5-51dd-9f52-5d26048ae145
-- title:
--   Lemma adjacent_sameleg_travel_positions_disjoint (Travel.AdjacentConsistent)
-- statement:
--   Auxiliary lemma `Tile.Construction.Travel.AdjacentConsistent.adjacent_sameleg_travel_positions_disjoint` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Travel.AdjacentConsistent`). Source docstring: Whole original adjacent same-leg TRAVEL passes have disjoint sites. The original At and actual passNext produce every output/parity/mode/frame fact. No independent word, liveness, geometry or classifier is assumed. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Travel/AdjacentConsistent.lean#L734

import Definitions.hex_68.hex_6f.Def_Tile_Construction_Arm_Trajectory_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Travel.AdjacentConsistent

open Tile.ATAM Tile.Geometry

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion Engine SourcePiece RunContext NativeFrame bitRun)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingEnvelope (At cK mk0 wTrv)

open Tile.Construction.Travel.Word (stageVal stageWord)

open Tile.Construction.Travel.RouteOK (modeAt)

open Tile.Construction.Passes.Fan.StructuralWord (chainId)

open Tile.Construction.Passes.Lift.Lift1J (Parity Ent Pt)

open Tile.Construction.Passes.Out.BtermLiftJ (sh tailC segC headCell headPiece segsC)

open Tile.Construction.Family.SelectKeyedRoute (Phase)

open Tile.Construction.Chain.LiftOutBox (sx)

theorem adjacent_sameleg_travel_positions_disjoint
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i stage : Nat}
    {ctx ctx' : RunContext} {f f' : NativeFrame}
    (hseg : Tile.Construction.Passes.Out.OutgoingLegs.segAt bay idx = .trv stage)
    (hA : At n root bay s idx i ctx f)
    (hi : i < stageVal n (chainId bay) stage)
    (hn : Tile.Construction.Arm.Passes.passNext ctx f = some (.outgoing ctx' f')) :
    List.Disjoint
      (((Tile.Construction.Arm.Passes.passPieces ctx).flatMap fun P =>
        Tile.Construction.Intake.DeliveryMoves.placed f (P.moves f.turn)).map Prod.fst)
      (((Tile.Construction.Arm.Passes.passPieces ctx').flatMap fun P =>
        Tile.Construction.Intake.DeliveryMoves.placed f' (P.moves f'.turn)).map Prod.fst) := by sorry

end AdjacentConsistent

end Travel

end Construction

end Tile
