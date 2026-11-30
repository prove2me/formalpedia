-- Prove2me | Theorems.hex_e1.hex_4b.Thm_LateralTheory_E_GluedCurveChartOverlaps_glued_curve_chart_overlap_is_pullback
-- name    : LateralTheory.E.GluedCurveChartOverlaps.glued_curve_chart_overlap_is_pullback
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T23:04:55.381084+00:00
-- url     : https://prove2.me/theorems/e14b6abd-051d-5976-93c9-4194742afd7d
-- title:
--   Glued Curve Chart Overlaps: glued curve chart overlap is pullback
-- statement:
--   The Glued Curve Chart Overlaps construction uses the glued curve chart overlap is pullback property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/GluedCurveChartOverlapIsPullback.lean#L53-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/GluedCurveChartOverlapIsPullback.lean#L53-L75

import Definitions.hex_c9.hex_d2.Def_Development_EtaleCohomology_EtaleSheaves_SpecSubalgebraPullbackLiftIsClosedImmersion
import Definitions.hex_69.hex_5a.Def_Development_EtaleCohomology_EtaleSheaves_GluedCurveChartOverlapIsPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafGlueProperPf
open LateralTheory LateralTheory.E LateralTheory.E.GluedCurveChartOverlaps
set_option backward.isDefEq.respectTransparency false

theorem LateralTheory.E.GluedCurveChartOverlaps.glued_curve_chart_overlap_is_pullback : LeafGluePullback := by sorry
