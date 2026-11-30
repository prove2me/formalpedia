-- Prove2me | Theorems.hex_e0.hex_5a.Thm_LateralTheory_E_LeafHalf1Pf_span_smul_le
-- name    : LateralTheory.E.LeafHalf1Pf.span_smul_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:56:10.410937+00:00
-- url     : https://prove2.me/theorems/e05add4e-7fd3-5ebd-af7b-fc03d3eb609b
-- title:
--   Leaf Half1 Pf: span smul le
-- statement:
--   The Leaf Half1 Pf construction uses the span smul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UnimodularBlockEqToHomValEqOne.lean#L43-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/UnimodularBlockEqToHomValEqOne.lean#L43-L47

import Definitions.hex_3c.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_LeafGeomPfLoc
import Definitions.hex_26.hex_54.Def_Development_EtaleCohomology_EtaleSheaves_UnimodularBlockEqToHomValEqOne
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafHalf1Pf

theorem LateralTheory.E.LeafHalf1Pf.span_smul_le {k : ℕ} {A : Type} [CommRing A] (c : A) (v : Fin k → A) :
    Ideal.span (Set.range (c • v)) ≤ Ideal.span (Set.range v) := by sorry
