-- Prove2me | Theorems.hex_fd.hex_7d.Thm_LateralTheory_E_LeafGeomPfLoc_unit_le
-- name    : LateralTheory.E.LeafGeomPfLoc.unit_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:52:04.843145+00:00
-- url     : https://prove2.me/theorems/fd7d3ce6-893d-577d-b206-3ced2362b90d
-- title:
--   Leaf Geom Pf Loc: unit le
-- statement:
--   The Leaf Geom Pf Loc construction uses the unit le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafGeomPfLoc.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafGeomPfLoc.lean#L16-L21

import Definitions.hex_10.hex_14.Def_Development_EtaleCohomology_EtaleSheaves_LeafGeomPf
import Definitions.hex_3c.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_LeafGeomPfLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.D2 LateralTheory.E.LeafGeomPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafGeomPfLoc

theorem LateralTheory.E.LeafGeomPfLoc.unit_le {X : Scheme.{0}} (f : Γ(X, ⊤)) {V : X.Opens} (h : V ≤ X.basicOpen f) :
    IsUnit ((X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op).hom f) := by sorry
