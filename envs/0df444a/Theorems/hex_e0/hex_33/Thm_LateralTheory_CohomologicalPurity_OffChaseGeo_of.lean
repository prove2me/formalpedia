-- Prove2me | Theorems.hex_e0.hex_33.Thm_LateralTheory_CohomologicalPurity_OffChaseGeo_of
-- name    : LateralTheory.CohomologicalPurity.OffChaseGeo_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:03:50.243537+00:00
-- url     : https://prove2.me/theorems/e033dd4d-8552-5ed5-bfde-0dbc46d5b545
-- title:
--   Cohomological Purity: Off Chase Geo of
-- statement:
--   The Cohomological Purity construction uses the Off Chase Geo of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/OffChaseGeoOf.lean#L229-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/OffChaseGeoOf.lean#L229-L239

import Definitions.hex_fa.hex_7d.Def_Development_EtaleCohomology_CohomologicalPurity_EtalePurityContinuityOffClosedOfLocalAndChase
import Definitions.hex_b4.hex_7f.Def_Development_EtaleCohomology_CohomologicalPurity_OffChaseGeoOf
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
open LateralTheory LateralTheory.CohomologicalPurity

theorem LateralTheory.CohomologicalPurity.OffChaseGeo_of (hAL : OCG_AL) (hBL : OCG_BL) (hBR : OCG_BR) : OffChaseGeo := by sorry
