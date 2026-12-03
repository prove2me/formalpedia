-- Prove2me | Theorems.hex_ee.hex_e4.Thm_LateralTheory_CohomologicalPurity_TubeCut_LeafCokPush_of
-- name    : LateralTheory.CohomologicalPurity.TubeCut.LeafCokPush_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T07:01:11.02774+00:00
-- url     : https://prove2.me/theorems/eee42460-74a7-5490-bdad-bb7c2108cb73
-- title:
--   Tube Cut: Leaf Cok Push of
-- statement:
--   The Tube Cut construction uses the Leaf Cok Push of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcOfEqvPfSq.lean#L53-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafExcOfEqvPfSq.lean#L53-L60

import Definitions.hex_36.hex_3f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcOfEqvPf
import Definitions.hex_95.hex_a2.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcOfEqvPfSq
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
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.TubeCut

theorem LateralTheory.CohomologicalPurity.TubeCut.LeafCokPush_of : LeafCokPush := by sorry
