-- Prove2me | Theorems.hex_fd.hex_36.Thm_Tile_Construction_Passes_Out_Word_bterm_output
-- name    : Tile.Construction.Passes.Out.Word.bterm_output
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:40:20.17398+00:00
-- url     : https://prove2.me/theorems/fd36b08c-c34a-4a66-ae50-413b7b1a80e6
-- title:
--   Lemma bterm_output (Passes.Out.Word)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Out.Word.bterm_output` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Out.Word`). Source docstring: W2-out for the `bterm` piece (`SourcePiece.output`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Out/Word.lean#L198

import Definitions.hex_26.hex_65.Def_Tile_Construction_Passes_Out_OutgoingSource
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.Word

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Passes.Out.PrefixEffect

open Tile.Construction.Select.PrefixEffect (OutputPath)

open Tile.Construction.Passes.Out.OutgoingSource (cbpData OutExit WordVersion SourcePiece)

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Encoding.SideEncoder (Mark)

theorem bterm_output {side : Fin 4} {odd : Bool} (w : WordVersion) (c : Content) (mk : Marks)
    (a : ℕ) (hw : w.bits = true :: bits (render c mk)) (hc : Framed c) (hs : mk.sstar = none)
    (hdag : mk.bdag = some a) (h1 : 1 ≤ a) (han : a ≤ c.n) (exit : OutExit w side odd) :
    (SourcePiece.bterm w side odd exit).output = true :: bits (render c (outMarks side c a)) := by sorry

end Word

end Out

end Passes

end Construction

end Tile
