-- Prove2me | Theorems.hex_f5.hex_01.Thm_Tile_Construction_Family_FSide_f_side_ok
-- name    : Tile.Construction.Family.FSide.f_side_ok
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T08:38:42.201913+00:00
-- url     : https://prove2.me/theorems/f5018be4-cbee-536d-b091-6d32ef3e1540
-- title:
--   Lemma f_side_ok (Family.FSideSource)
-- statement:
--   Auxiliary lemma `Tile.Construction.Family.FSide.f_side_ok` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Family.FSideSource`). Source docstring: **The side-tag aware F source exclusion.** The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/FSideSource.lean#L40

import Definitions.hex_27.hex_b4.Def_Tile_Construction_Family_FProbeTdm_grp
import Definitions.hex_a0.hex_ed.Def_Tile_Construction_Labels_LabelHead_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Family.FSide

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.F0TaggedCore (FGlue render)

theorem f_side_ok (d : Direction 3) (g : FGlue) (hg :
    Tile.Construction.Labels.LabelOwnershipR1F.sourceAllows d g) :
    OK g.1 := by sorry

end FSide

end Family

end Construction

end Tile
