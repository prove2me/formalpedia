-- Prove2me | Theorems.hex_f0.hex_f4.Thm_Tile_Construction_Native_WritersFull_q6_not_cross
-- name    : Tile.Construction.Native.WritersFull.q6_not_cross
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:18:08.590499+00:00
-- url     : https://prove2.me/theorems/f0f4d21c-750a-4a95-8cb5-a063b9cf9a7d
-- title:
--   Lemma q6_not_cross (Native.WritersFull)
-- statement:
--   Auxiliary lemma `Tile.Construction.Native.WritersFull.q6_not_cross` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Native.WritersFull`). Source docstring: **(b) No even crossing cell is a `q6Lane` cell**: a deep one by depth, a shallow one by `shallow_final`, `tdnEven_shape` and the static seam (`seam_static_guards`, even TDN against odd Q6SER meets only at guards). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Native/WritersFull.lean#L317

import Definitions.hex_91.hex_e0.Def_Tile_Construction_Head_EvenTemplates
import Definitions.hex_a4.hex_0f.Def_Tile_Construction_Native_Writers
import Definitions.hex_07.hex_e3.Def_Tile_Construction_Native_WritersFull
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Native.WritersFull

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.ATAM.R5Service (Macro Side Edge Cell Tile3)

open Tile.Construction.Probe.CrossBlock

open Tile.Construction.Model.ServiceInstallLayout

open Tile.Construction.Model.ServiceModel

open Tile.Construction.Chain.RetentionCommit (InStrip InCube at_)

open Tile.Construction.Model.Scale (Pt)

open Tile.Construction.Chain.RetentionHome (Lz hz Site leg PassTemplates)

open Tile.Construction.Intake.Lane (laneCell lanePt)

open Tile.Construction.Native.Writers (handOwn)

open Tile.Construction.Chain.Chain (cp)

open Tile.Construction.Model.ServiceSeam (qGeo isGuard)

open Tile.Construction.Chain.RegionOwned (InLaneBox)

open Tile.Construction.Passes.Tdn.KSep (Kind kCells slotOK)

open Tile.Construction.Head.EvenTemplates (IsFinal tdnEven evenTemplates)

export Tile.Construction.Head.EvenTemplates (IsFinal tdnEven evenTemplates)

section Shape

open Tile.Construction.Passes.Tdn.KPass

open Tile.Construction.Passes.Tdn.KTables

open Tile.Construction.Chain.TdnBox

end Shape

theorem q6_not_cross (n : ℕ) {b c : Macro} {p : Cell}
    (hp : p ∈ crossCells n (evenTemplates n) b) (hq : p ∈ q6Lane n c) : False := by sorry

end WritersFull

end Native

end Construction

end Tile
