-- Prove2me | Theorems.hex_f3.hex_79.Thm_Tile_Construction_Select_SameTakeOutput_same_take_exit_output_unique
-- name    : Tile.Construction.Select.SameTakeOutput.same_take_exit_output_unique
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T10:30:18.406133+00:00
-- url     : https://prove2.me/theorems/f379b0ef-d82b-59fd-86a3-2923e86649d2
-- title:
--   Lemma same_take_exit_output_unique (Select.SameTakeOutput)
-- statement:
--   Auxiliary lemma `Tile.Construction.Select.SameTakeOutput.same_take_exit_output_unique` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Select.SameTakeOutput`). Source docstring: Two actual live exits that pass the very same even SELECT TAKE write identical *entire* output words. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/SameTakeOutput.lean#L26

import Definitions.hex_df.hex_da.Def_Tile_Construction_Prefix_Source
import Definitions.hex_bb.hex_85.Def_Tile_Construction_Select_Payload
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Select.SameTakeOutput

open Tile.Geometry Tile.Simulation

open Tile.Construction.Prefix.Source

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

open Tile.Construction.Select.SiteIndex (bits)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (CbpExit)

theorem same_take_exit_output_unique
    (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (role : SelectStationRole)
    (hodd : role.odd = false) (htake : role.IsTake)
    (W p : Nat) (s : Fin 4)
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode W role.word.bits p s)
    (ex₁ ex₂ :
      CbpExit role.word role.side role.odd 3)
    (hpre₁ :
      role.trace.writtenPrefix ++ [role.trace.row.bp] <+: ex₁.output)
    (hpre₂ :
      role.trace.writtenPrefix ++ [role.trace.row.bp] <+: ex₂.output) :
    ex₁.output = ex₂.output := by sorry

end SameTakeOutput

end Select

end Construction

end Tile
