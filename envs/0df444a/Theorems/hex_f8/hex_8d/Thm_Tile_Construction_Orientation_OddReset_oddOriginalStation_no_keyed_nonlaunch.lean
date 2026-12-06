-- Prove2me | Theorems.hex_f8.hex_8d.Thm_Tile_Construction_Orientation_OddReset_oddOriginalStation_no_keyed_nonlaunch
-- name    : Tile.Construction.Orientation.OddReset.oddOriginalStation_no_keyed_nonlaunch
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T03:54:45.150085+00:00
-- url     : https://prove2.me/theorems/f88d33d2-3a39-5f68-bba8-61b3a6720b36
-- title:
--   Lemma oddOriginalStation_no_keyed_nonlaunch (Orientation.OddReset)
-- statement:
--   Auxiliary lemma `Tile.Construction.Orientation.OddReset.oddOriginalStation_no_keyed_nonlaunch` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Orientation.OddReset`). Source docstring: Exact stronger rendered theorem: same original r and post-elbow x, arbitrary physical e, keyed parity/key/Port and independent frame j. No equality between full tiles is deduced from a label equality. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/OddReset.lean#L636

import Definitions.hex_ad.hex_0f.Def_Tile_Construction_Native_DispData_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Orientation.OddReset

open Tile.ATAM Tile.Geometry

open Tile.Checker

open Tile.Checker.CBPDescriptor

open Tile.Construction.Select.Select

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Family.SelectKeyedRoute (parityName phaseName keyName)

theorem oddOriginalStation_no_keyed_nonlaunch
    (k : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData k).rows)
    (x : Slot)
    (hx : x ∈ Tile.Construction.Passes.Cbp.Elbow.elbowSlots
      ((Tile.Construction.Family.Select.oddData k).slots r.b r.bp))
    (e : Direction 3)
    (parity : Bool)
    (key : Tile.Construction.Family.SelectKeyedRoute.Key)
    (p : Tile.Construction.Family.SelectKeyedRoute.Port)
    (hp : p ≠ .launch)
    (j : Fin 4) :
    Tile.Construction.Native.SelectClassifier.renderSelect k true
      ((Tile.Construction.Family.Select.oddData k).tile x.2.1 r) e ≠
      some (Tile.Construction.Frames.Frozen.label j
        (Tile.Construction.Family.SelectKeyedRoute.spell k parity key p)) := by sorry

end OddReset

end Orientation

end Construction

end Tile
