-- Prove2me | Theorems.hex_f6.hex_25.Thm_Tile_Construction_Dispatch_Admission_raw_dispatch_admitted
-- name    : Tile.Construction.Dispatch.Admission.raw_dispatch_admitted
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:25:10.177687+00:00
-- url     : https://prove2.me/theorems/f625bab6-85e6-574a-a830-84de9e9fda35
-- title:
--   Lemma raw_dispatch_admitted (Dispatch.Admission)
-- statement:
--   Auxiliary lemma `Tile.Construction.Dispatch.Admission.raw_dispatch_admitted` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Dispatch.Admission`). Source docstring: Every original DISPATCH source constructor is admitted from the existing checked source-class leaves, preserving the actual occurrence, its dependent index/frame/word and the selected-root binding. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Dispatch/Admission.lean#L28

import Definitions.hex_15.hex_6b.Def_Tile_Construction_Select_SeamLifts
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Dispatch.Admission

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

theorem raw_dispatch_admitted
    (raw : RawSkeleton history) {N : Nat} (T : Tower raw N)
    (c : history.NonseedOccurrence) (hc : history.rank c = N)
    (a : history.NonseedOccurrence) (ha : history.rank a < history.rank c)
    (rawparent : (raw.parent c).atom.ref = .birth (history.rank a))
    (d : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence)
    (registered : (prevOf T c hc a ha).source = .dispatch d) :
    Tile.Construction.Select.SeamLifts.Admitted raw c (prevOf T c hc) := by sorry

end Admission

end Dispatch

end Construction

end Tile
