-- Prove2me | Theorems.hex_ea.hex_02.Thm_Tile_Construction_Take_Classification_column_excl
-- name    : Tile.Construction.Take.Classification.column_excl
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T18:57:32.2275+00:00
-- url     : https://prove2.me/theorems/ea028321-07c3-5a29-9b21-54220ea0320a
-- title:
--   Lemma column_excl (Take.Classification)
-- statement:
--   Auxiliary lemma `Tile.Construction.Take.Classification.column_excl` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Take.Classification`). Source docstring: A station tile of an actual CBP column from a non-SELECT header. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Take/Classification.lean#L112

import Definitions.hex_d8.hex_08.Def_Tile_Construction_Take_Classification
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Take.Classification

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Platform.StaticContracts

open Tile.Construction.Labels.LabelHead Tile.Construction.Passes.Cbp.TakeExclusion

theorem column_excl (side : Fin 4) (odd : Bool) (start : Nat) (header : InstalledCbp.Header)
    (hne : header ≠ .select) (heq : start = header.index) (word : List Bool)
    (column : Fin word.length) (trace : CbpColumn side odd start word column)
    (offset : Position 3) (m : StringMove)
    (hm : m ∈ ((cbpData side odd).slots trace.row.b trace.row.bp).map fun slot =>
      (Position.translate offset slot.1,
        Tile.Construction.Frames.Frozen.tile (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex side)
          (GlueLift.liftTile (fun l => Tile.Construction.Family.SelectSpelling.spell side (odd, l))
            ((cbpData side odd).tile slot.2.1 trace.row)))) :
    Excl m.2 := by sorry

end Classification

end Take

end Construction

end Tile
