-- Prove2me | Theorems.hex_e0.hex_4c.Thm_Tile_Construction_Orientation_CertSelNativeProved_H4
-- name    : Tile.Construction.Orientation.CertSelNativeProved.H4
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T12:19:59.952049+00:00
-- url     : https://prove2.me/theorems/e04c38b4-a800-5d7e-9341-cc5ccba5cc36
-- title:
--   Lemma H4 (Orientation.CertSelNativeProved)
-- statement:
--   Auxiliary lemma `Tile.Construction.Orientation.CertSelNativeProved.H4` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Orientation.CertSelNativeProved`). Source docstring: **`H4`.** The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/CertSelNativeProved.lean#L1090

import Definitions.hex_7d.hex_39.Def_Tile_Construction_Orientation_CertSelNativeProved
import Definitions.hex_48.hex_5e.Def_Tile_Construction_Select_CertSel
import Definitions.hex_06.hex_77.Def_Tile_Construction_Select_ShapeFacts_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Orientation.CertSelNativeProved

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select

open Tile.Construction.Family.SelectSpelling (spell nativeSpell? evenTemplates stationNames keyNames stationStateNames stationPositiveQOrder)

open Tile.Construction.Select.StoreSpelling

open Tile.Construction.Native.CommonSelectSourceDecoder (StateName)

open Tile.Construction.Select.Fibres (StockLabel)

open Tile.Construction.Select.CertNative (Checked X0 SelExhaustion)

open Tile.Construction.Labels.SelExhaustion (CL tab oddD σk DigitBF)

open Tile.Construction.Labels.BFNamespaceCensus (BFNs ForeignBF bfTails Stem Pre)

open Tile.Construction.Native.SelectClassifier (renderSelect)

open Tile.Construction.Select.CertSel (CertSel)

section Checks

end Checks

section Checked

end Checked

section H023

end H023

section H1

end H1

section Strings

end Strings

section Fan

open Tile.Construction.Passes.Fan.Route

open Tile.Construction.Passes.Fan.StructuralRouteRoles

open Tile.Construction.Passes.Fan.StructuralGuide (Pt toward)

open Tile.Construction.Passes.Fan.Core (gateTile westTile)

end Fan

section H4

set_option backward.isDefEq.respectTransparency false in
theorem H4 (k : Fin 4) : ∀ t e l, Checked (tab k) t e → t e = some l →
    ¬ FBc (σk k e).opposite
      (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex k) (spell k (false, l))) := by sorry

end H4

end CertSelNativeProved

end Orientation

end Construction

end Tile
