-- Prove2me | Theorems.hex_e8.hex_e5.Thm_Tile_Construction_Passes_Fan_OutApart_fan_out_apart
-- name    : Tile.Construction.Passes.Fan.OutApart.fan_out_apart
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:23:56.513199+00:00
-- url     : https://prove2.me/theorems/e8e58a95-df89-59c6-aeed-dc70593a6a47
-- title:
--   Lemma fan_out_apart (Passes.Fan.OutApart)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Fan.OutApart.fan_out_apart` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Fan.OutApart`). Source docstring: **The FAN row of `ρ` toward `bay` and an OUT pass of `ρ` on any bay `b` share no site.** The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fan/OutApart.lean#L389

import Definitions.hex_95.hex_d5.Def_Tile_Construction_Intake_ProspectiveReceiver_grp
import Definitions.hex_9b.hex_b6.Def_Tile_Construction_Passes_Fan_Level
import Definitions.hex_a4.hex_40.Def_Tile_Construction_Passes_Fan_OutLevel
import Definitions.hex_10.hex_0e.Def_Tile_Construction_Passes_Out_OutgoingEnvelope_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Fan.OutApart

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame SourcePiece StringMove RunContext OutColumn OutExit WordVersion cbpData)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingLegs (Seg segAt legAt)

open Tile.Construction.Passes.Out.OutgoingEnvelope (At fr wOut)

open Tile.Construction.Passes.Out.OutgoingFrames (ptOf)

open Tile.Construction.Passes.Cbp.GridNodup (Bits X LevelData pairOK up)

open Tile.Construction.Passes.Fan.Level (fanLevel stateClass)

open Tile.Construction.Passes.Cbp.Level (cbpLevel)

open Tile.Construction.Passes.Fan.OutLevel (fanBay couple)

noncomputable section

section Bterm

open Tile.Construction.Passes.Out.BtermLiftJ (tailC segC segsC headPiece sh)

end Bterm

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem fan_out_apart {ρ : Root} (hanch : Tile.Construction.Dispatch.Anchor.AnchoredRoot code hcode
    hseed ρ)
    (hcan : Tile.Construction.Dispatch.Anchor.CanonicalRoot code hcode ρ) (bay b : Fin 3)
        {s idx i : ℕ}
    {P : SourcePiece} {f : NativeFrame} {a : StringMove}
    (hs : ρ.frame.turn.val = s % 4)
    (hA : At code.tiles.length ρ b s idx i P.context f) (hout : segAt b idx = .out)
    (ha : a ∈ P.moves f.turn) :
    ∀ m ∈ Tile.Construction.Intake.DeliveryMoves.fanMoves ρ bay, m.1 ≠ f.place a.1 := by sorry

end

end OutApart

end Fan

end Passes

end Construction

end Tile
