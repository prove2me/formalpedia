-- Prove2me | Theorems.hex_ff.hex_ed.Thm_Tile_Construction_Arm_Parents_tdm_at_serial
-- name    : Tile.Construction.Arm.Parents.tdm_at_serial
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:39:08.606499+00:00
-- url     : https://prove2.me/theorems/ffed8838-eb47-5617-b745-f82c0346f9dc
-- title:
--   Lemma tdm_at_serial (Arm.Parents)
-- statement:
--   Auxiliary lemma `Tile.Construction.Arm.Parents.tdm_at_serial` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Arm.Parents`). Source docstring: The original scheduled context supplies the positive TDM word length. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Arm/Parents.lean#L1453

import Definitions.hex_68.hex_6f.Def_Tile_Construction_Arm_Trajectory_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Arm.Parents

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.FiniteSingletonTrace (PhysicalMove PhysicalTile)

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove SourcePiece WordVersion Engine bitRun plainTile)

open Tile.Construction.Intake.DeliveryLinks (Move SLink Serial Linked)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root CbpExit)

open Tile.Construction.Select.PrefixEffect (OutputPath)

open Tile.Construction.Select.Tail

open Tile.Construction.Intake.DeliveryMoves (placed)

noncomputable section

namespace Travel

open Tile.Construction.Passes.Lift.PaintChain

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Construction.Family.SelectKeyedRoute (Port tailStep)

open Tile.Construction.Passes.Lift.Lift1J (relabel relabelMove)

end Travel

namespace NegativeShear

open Tile.Checker.TreeStock (pos yp ym zp zm)

end NegativeShear

theorem tdm_at_serial {n : Nat} {root : Root} {bay : Fin 3} {s idx i : Nat}
    (w : WordVersion) (j : Tile.Construction.Passes.Tdm.Core.Pass) (mode p : Bool) (f : NativeFrame)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i ⟨w,.tdm j mode p⟩ f) :
    Serial ((Tile.Construction.Arm.Passes.passPieces ⟨w,.tdm j mode p⟩).flatMap fun P =>
      placed f (P.moves f.turn)) := by sorry

end

end Parents

end Arm

end Construction

end Tile
