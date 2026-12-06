-- Prove2me | Theorems.hex_df.hex_da.Thm_Tile_Construction_Passes_Tdm_StationRegistration_StationNamespace_regular_free
-- name    : Tile.Construction.Passes.Tdm.StationRegistration.StationNamespace.regular_free
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T17:59:31.786965+00:00
-- url     : https://prove2.me/theorems/dfda35cd-db2e-5c14-bf0c-19986c161731
-- title:
--   Lemma regular_free (Passes.Tdm.StationRegistration)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Tdm.StationRegistration.StationNamespace.regular_free` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Tdm.StationRegistration`). Source docstring: All catalogue schemas with an already checked separating grammar. The two structural Q6 stock folds are handled from their actual sources. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Tdm/StationRegistration.lean#L158

import Definitions.hex_27.hex_c4.Def_Tile_Construction_Passes_Tdn_RouteRegistration_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Tdm.StationRegistration

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

namespace StationNamespace

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

open Tile.Construction.Family.ProbeTailOwnForeign (drpStems q6dStems)

open Tile.Construction.Passes.Tdm.StationHeadGrammar (SepL StemInL)

theorem regular_free (fam : Tile.Construction.Labels.Inventory.Fam)
    (nonF : ∀ j, fam ≠ .f j)
    (notEven : ∀ j, fam ≠ .q6e j)
    (notZ : ∀ j, fam ≠ .z10b j) :
    Free Ns (Tile.Construction.Labels.Inventory.r5Inventory.family fam) := by sorry

end StationNamespace

end StationRegistration

end Tdm

end Passes

end Construction

end Tile
