-- Prove2me | Theorems.hex_f1.hex_48.Thm_Tile_Construction_Passes_Delay_Cube_delay_moves_box
-- name    : Tile.Construction.Passes.Delay.Cube.delay_moves_box
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:50:05.181658+00:00
-- url     : https://prove2.me/theorems/f14813f0-dff2-5e98-b8ed-433b146597cd
-- title:
--   Lemma delay_moves_box (Passes.Delay.Cube)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Delay.Cube.delay_moves_box` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Delay.Cube`). Source docstring: **Every DELAY source piece lies in the repaired pass box** of its current generation frame: `x ∈ [-3, 32L+20]`, `y ∈ [-15, 25]`, `z ∈ [-8, 18]`. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Delay/Cube.lean#L348

import Definitions.hex_10.hex_0e.Def_Tile_Construction_Passes_Out_OutgoingEnvelope_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

noncomputable section

namespace Tile.Construction.Passes.Delay.Cube

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.Construction.Chain.RetentionHome (vec place Leg Lz hz)

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Chain.RetentionCommit (InCube)

section Routes

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Out.OutgoingFrames (ptOf)

end Routes

section Pieces

open Tile.Construction.Passes.Delay.Control

open Tile.Construction.Passes.Delay.StructuralRouteGeometry

open Tile.Construction.Passes.Out.OutgoingFrames (ptOf)

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece DelayRun)

theorem delay_moves_box (piece : SourcePiece) (run : DelayRun)
    (hk : piece.context.kind = .delay run) (hL : 1 ≤ run.word.bits.length) (j : Fin 4)
    {m : Tile.Construction.Passes.Out.OutgoingSource.StringMove} (hm : m ∈ piece.moves j) :
    InBox (-3) (32 * (run.word.bits.length : ℤ) + 20) (-15) 25 (-8) 18 (ptOf m.1) := by sorry

end Pieces

end Cube

end Delay

end Passes

end Construction

end Tile

end
