-- Prove2me | Theorems.hex_f2.hex_d5.Thm_Tile_Construction_Arm_WholeArmConsistent_same_leg_tiles
-- name    : Tile.Construction.Arm.WholeArmConsistent.same_leg_tiles
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:44:43.068831+00:00
-- url     : https://prove2.me/theorems/f2d55eca-2d48-490b-9de5-5553dcfb9b72
-- title:
--   Lemma same_leg_tiles (Arm.WholeArmConsistent)
-- statement:
--   Auxiliary lemma `Tile.Construction.Arm.WholeArmConsistent.same_leg_tiles` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Arm.WholeArmConsistent`). Source docstring: Every same-leg branch uses the original coupled pass pair. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Arm/WholeArmConsistent.lean#L441

import Definitions.hex_68.hex_6f.Def_Tile_Construction_Arm_Trajectory_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Arm.WholeArmConsistent

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Passes.Out.OutgoingSource (RunContext RunKind NativeFrame SourcePiece StringMove DelayRun HandoffTarget WordVersion OutExit EntryRef)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root)

open Tile.Construction.Passes.Out.OutgoingEnvelope (At fr wLift0)

open Tile.Construction.Passes.Out.OutgoingLegs (segAt legAt len tdnOff)

open Tile.Construction.Arm.Passes (passPieces passNext Adv liftPieces outPieces)

open Tile.Construction.Arm.Trajectory (ShortPair OrderedPair)

noncomputable section

theorem same_leg_tiles
    {n : Nat} {root : Root} {bay : Fin 3} {s idx i j : Nat}
    {ctx ctx' : RunContext} {f g : NativeFrame}
    {P Q : SourcePiece} {a b : StringMove}
    (hcb : root.content.cb = Tile.Construction.Seed.MacroSeedWord.seedCB n)
    (hP : P ∈ passPieces ctx) (hQ : Q ∈ passPieces ctx')
    (hA : At n root bay s idx i ctx f)
    (hB : At n root bay s idx j ctx' g)
    (hcP : P.context = ctx) (hcQ : Q.context = ctx')
    (hij : i ≤ j)
    (hshort : ShortPair idx i idx j (ctx, f) (ctx', g))
    (ha : a ∈ P.moves f.turn) (hb : b ∈ Q.moves g.turn)
    (he : f.place a.1 = g.place b.1) :
    a.2 = b.2 := by sorry

end

end WholeArmConsistent

end Arm

end Construction

end Tile
