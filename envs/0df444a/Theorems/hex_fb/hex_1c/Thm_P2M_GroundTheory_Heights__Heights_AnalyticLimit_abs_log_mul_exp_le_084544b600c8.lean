-- Prove2me | Theorems.hex_fb.hex_1c.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_abs_log_mul_exp_le_084544b600c8
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_abs_log_mul_exp_le_084544b600c8
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:07:26.87558+00:00
-- url     : https://prove2.me/theorems/fb1cd4c5-c187-5bdc-8fc1-b37a9d4c0338
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit abs log mul exp le 084544b600c8: P2 M Ground Theory Heights  Heights Analytic Limit abs log mul exp le 084544b600c8
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit abs log mul exp le 084544b600c8 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit abs log mul exp le 084544b600c8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PLogNormSecIntegrable.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PLogNormSecIntegrable.lean#L13-L17

import Mathlib
import Definitions.hex_87.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLogNormSecIntegrable
import Definitions.hex_07.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeN
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_12.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PLogNormSecIntegrable
import Theorems.hex_3b.hex_86.Thm_ReciprocityTheory_AnForm_M_locDensCont

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsSection MIntegrable logNormSec locDens
  locDensCont)

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_abs_log_mul_exp_le_084544b600c8 {a : ℝ} (t : ℝ) (ha : 0 ≤ a) :
    |Real.log (a * Real.exp t)| ≤ |Real.log a| + |t| := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«abs_log_mul_exp_le» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_abs_log_mul_exp_le_084544b600c8
