-- Prove2me | Theorems.hex_f5.hex_87.Thm_GlobalTheory_GoodTop_integrableOn_poincare_disc
-- name    : GlobalTheory.GoodTop.integrableOn_poincare_disc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:34:44.932201+00:00
-- url     : https://prove2.me/theorems/f58777de-6fd7-5642-8910-12aa4b4b3e0b
-- title:
--   Good Top: integrable On poincare disc
-- statement:
--   The Good Top construction uses the integrable On poincare disc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrableOnPoincareAreaDensityPuncturedDisc.lean#L8-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrableOnPoincareAreaDensityPuncturedDisc.lean#L8-L34

import Mathlib
import Definitions.hex_65.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EndValuedForm11Coeffs
import Definitions.hex_12.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnInvMulLogSqNearZeroStatement
import Definitions.hex_ee.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnPoincareAreaDensityPuncturedDisc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open GlobalTheory GlobalTheory.GoodTop

theorem GlobalTheory.GoodTop.integrableOn_poincare_disc :
    IntegrableOn (fun z : ℂ => (‖z‖ * |Real.log ‖z‖|)⁻¹ ^ 2) (Metric.closedBall 0 (1 / 2)) := by sorry
