-- Prove2me | Theorems.hex_fb.hex_9e.Thm_Tile_Construction_Family_Owners_owner_cases
-- name    : Tile.Construction.Family.Owners.owner_cases
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:19:03.437196+00:00
-- url     : https://prove2.me/theorems/fb9e4f53-3e4f-59e6-8925-a432acba6841
-- title:
--   Lemma owner_cases (Family.Owners)
-- statement:
--   Auxiliary lemma `Tile.Construction.Family.Owners.owner_cases` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Family.Owners`). Source docstring: **Every installed tile carrying a frame-2 RET-side label is a repaired RET tile of the same side, a framed RACE55 tile of the same side or the side gate.** The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/Owners.lean#L193

import Definitions.hex_15.hex_c2.Def_Tile_Construction_Family_FChainLft_grp
import Definitions.hex_80.hex_a8.Def_Tile_Construction_Return_RetRows
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Family.Owners

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Labels.Inventory

open Tile.Construction.Return.Generated (Label inventoryTileAt startT Entry)

open Tile.Construction.Return.RetNativeJ (retRows rotD fN sideName)

open Tile.Construction.Return.RetResidue (fS)

open Tile.Construction.Return.RetLabels

open Tile.Construction.Return.RetRows

open Tile.Construction.Family.CensusA (RetFree)

open Tile.Construction.Race.Race55Source (BaseLabel Role nativeTile stringFamily)

open Tile.Construction.Native.QT (rhoPow)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock

theorem owner_cases (x : PhysicalTile 3 String) (hx : x ∈
    Tile.Construction.Platform.TileNumbering.installedInventory.stock)
    (d : Direction 3) (y : String) (s : Fin 4) (hy : '#' ∉ y.toList)
    (hR : RetNs y ∨ y = "c43-r1-win-climb[in]")
    (h : x d = some ((y ++ tag s) ++ "@F2")) :
    (∃ i : Fin 305, i ∈ w11 ++ realC ++ realD ∧ i.val ≠ 199 ∧
        x = fN 2 s (inventoryTileAt i.val) ∧
        ∃ (e' : Direction 3) (g' : Label), inventoryTileAt i.val e' = some g' ∧ stripped g' = y) ∨
    (∃ (r : Role) (d' : Direction 3) (b : BaseLabel),
        x = Tile.Construction.Frames.Frozen.tile 2 (stringFamily.gen (s, r)) ∧
        Tile.Construction.Race.Race55Source.Port r d' b ∧
            Tile.Construction.Race.Race55Source.baseSpell b = y) ∨
    (y = "c43-r1-ret[D,gate]" ∧ x = Tile.Construction.Frames.FrozenBgateSides.key s 2) := by sorry

end Owners

end Family

end Construction

end Tile
