-- Prove2me | Theorems.hex_f7.hex_9b.Thm_LateralTheory_CohomologicalPurity_Thom_ExcSp_leafExcSp_of
-- name    : LateralTheory.CohomologicalPurity.Thom.ExcSp.leafExcSp_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:53:57.741236+00:00
-- url     : https://prove2.me/theorems/f79bd495-e6bf-5f58-893a-e09ac84d0637
-- title:
--   Exc Sp: leaf Exc Sp of
-- statement:
--   The Exc Sp construction uses the leaf Exc Sp of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcSpPf.lean#L38-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcSpPf.lean#L38-L50

import Definitions.hex_a2.hex_d6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafThomCut
import Definitions.hex_7f.hex_b2.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcSpPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Thom LateralTheory.CohomologicalPurity.Thom.ExcSp

theorem LateralTheory.CohomologicalPurity.Thom.ExcSp.leafExcSp_of (hQ : LeafConeQI) (hR : LeafHsRel) : LeafExcSp := by sorry
