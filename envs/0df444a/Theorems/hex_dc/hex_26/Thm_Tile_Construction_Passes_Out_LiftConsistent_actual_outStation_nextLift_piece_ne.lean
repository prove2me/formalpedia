-- Prove2me | Theorems.hex_dc.hex_26.Thm_Tile_Construction_Passes_Out_LiftConsistent_actual_outStation_nextLift_piece_ne
-- name    : Tile.Construction.Passes.Out.LiftConsistent.actual_outStation_nextLift_piece_ne
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:39:25.908839+00:00
-- url     : https://prove2.me/theorems/dc26eba9-9b98-58fa-b1b5-af3f1e3e3da3
-- title:
--   Lemma actual_outStation_nextLift_piece_ne (Passes.Out.LiftConsistent)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Out.LiftConsistent.actual_outStation_nextLift_piece_ne` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Out.LiftConsistent`). Source docstring: Both source parts together are the whole actually emitted LIFT piece. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Out/LiftConsistent.lean#L687

import Definitions.hex_68.hex_6f.Def_Tile_Construction_Arm_Trajectory_grp
import Definitions.hex_bd.hex_bf.Def_Tile_Construction_Passes_Out_LiftConsistent
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.LiftConsistent

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

end Tile.Construction.Passes.Out.LiftConsistent

namespace Tile.Construction.Passes.Out.LiftConsistent.LiftRoute

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Chain.LiftOutBox

end Tile.Construction.Passes.Out.LiftConsistent.LiftRoute

namespace Tile.Construction.Passes.Out.LiftConsistent

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource (WordVersion OutExit NativeFrame SourcePiece StringMove plainTile)

theorem actual_outStation_nextLift_piece_ne
    (w : WordVersion) (side : Fin 4) (odd : Bool) (ex : OutExit w side odd)
    (c : Fin w.bits.length) (f : NativeFrame)
    (key : Tile.Construction.Passes.Lift.Lft1Route.RouteKey)
    (live : Tile.Construction.Passes.Lift.Lft1Shear.finalRouteKey
        (Tile.Construction.Passes.Out.OutgoingSource.Engine.finalState .lift1
      (LiftRoute.nextWord w side odd ex).bits)=some key)
    (mOut mLift : StringMove)
    (hOut : mOut ∈ (SourcePiece.outStation w side odd c
      (Tile.Construction.Arm.Passes.outTrace ex c)).moves f.turn)
    (hLift : mLift ∈ (SourcePiece.lift1 (LiftRoute.nextWord w side odd ex)
      (Tile.Construction.Passes.Delay.Control.Parity.ofBool (!odd)) key live).moves
        (f.shift (pos 0 17 0)).turn) :
    f.place mOut.1 ≠ (f.shift (pos 0 17 0)).place mLift.1 := by sorry

end LiftConsistent

end Out

end Passes

end Construction

end Tile
