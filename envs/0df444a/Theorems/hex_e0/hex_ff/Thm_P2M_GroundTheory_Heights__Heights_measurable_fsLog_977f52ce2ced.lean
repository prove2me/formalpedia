-- Prove2me | Theorems.hex_e0.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_measurable_fsLog_977f52ce2ced
-- name    : P2M_GroundTheory_Heights__Heights_measurable_fsLog_977f52ce2ced
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T11:41:28.636681+00:00
-- url     : https://prove2.me/theorems/e0ff50a5-8aeb-56d2-93ff-c441c0f197e8
-- title:
--   P2 M Ground Theory Heights  Heights measurable fs Log 977f52ce2ced: P2 M Ground Theory Heights  Heights measurable fs Log 977f52ce2ced
-- statement:
--   The P2 M Ground Theory Heights  Heights measurable fs Log 977f52ce2ced construction uses the P2 M Ground Theory Heights  Heights measurable fs Log 977f52ce2ced property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PConeIntegralChart.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ArithmeticBezout/PConeIntegralChart.lean#L20-L24

import Mathlib
import Definitions.hex_e5.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsConeChartArea
import Definitions.hex_06.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsConeChartIntegrable
import Definitions.hex_75.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PFsLogSmul
import Definitions.hex_60.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeIntegralChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G.Geo (MRing PBlk IsSheet sheetDensity ptsIntegralAt pot)

theorem P2M_GroundTheory_Heights__Heights_measurable_fsLog_977f52ce2ced {n : ℕ} (h : HermNorm n) (u : Fin n → ℂ) : Measurable (fsLog h u) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«measurable_fsLog» := P2M_GroundTheory_Heights__Heights_measurable_fsLog_977f52ce2ced
