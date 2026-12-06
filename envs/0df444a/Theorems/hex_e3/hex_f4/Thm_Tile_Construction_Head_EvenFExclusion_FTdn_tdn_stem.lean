-- Prove2me | Theorems.hex_e3.hex_f4.Thm_Tile_Construction_Head_EvenFExclusion_FTdn_tdn_stem
-- name    : Tile.Construction.Head.EvenFExclusion.FTdn.tdn_stem
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:02:29.124802+00:00
-- url     : https://prove2.me/theorems/e3f4c860-31bf-50db-9650-f328f13f2dd6
-- title:
--   Lemma tdn_stem (Head.EvenFTdn)
-- statement:
--   Auxiliary lemma `Tile.Construction.Head.EvenFExclusion.FTdn.tdn_stem` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Head.EvenFTdn`). Source docstring: **TDN stems on every face.** Every face label of every tile of the R5 F0 TDN component (stations with their bridges and outer shear, guide, fork, keyed return route) begins with a literal carrying a character distinct from the even ordinary HEAD output. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Head/EvenFTdn.lean#L695

import Definitions.hex_89.hex_1d.Def_Tile_Construction_Head_EvenOutRegistration_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

set_option linter.unusedSimpArgs false

namespace Tile.Construction.Head.EvenFExclusion

namespace FTdn

open Tile.ATAM Tile.Geometry

open Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core

namespace TdnStem

end TdnStem

theorem tdn_stem :
    Tile.Construction.Family.F0Tdn.componentFamily.FaceLabelsIn
      (fun _ ℓ => Stem ℓ) := by sorry

end FTdn

end EvenFExclusion

end Head

end Construction

end Tile
