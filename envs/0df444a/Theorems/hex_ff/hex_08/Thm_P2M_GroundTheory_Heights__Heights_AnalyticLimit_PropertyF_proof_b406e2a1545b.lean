-- Prove2me | Theorems.hex_ff.hex_08.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_PropertyF_proof_b406e2a1545b
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_PropertyF_proof_b406e2a1545b
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T05:07:00.116236+00:00
-- url     : https://prove2.me/theorems/ff088e92-2d73-43a1-94a3-91a14230a1d2
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit Property F proof b406e2a1545b: P2 M Ground Theory Heights  Heights Analytic Limit Property F proof b406e2a1545b
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit Property F proof b406e2a1545b construction uses the P2 M Ground Theory Heights  Heights Analytic Limit Property F proof b406e2a1545b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PPropertyF.lean#L81-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PPropertyF.lean#L81-L176

import Mathlib
import Definitions.hex_4d.hex_9d.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_C2ConvergenceHypothesesNonempty
import Definitions.hex_00.hex_58.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PPropertyF
import Theorems.hex_95.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_RegularizedMaxConvergenceC2_proof_f4030eb08b08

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
open Filter Topology Metric
open ReciprocityTheory.AnForm.A (regMax Mollifier)
open ReciprocityTheory.AnForm.M (FinHolAtlas)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData RegCharts errE errorWithLinear ell)
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_PropertyF_proof_b406e2a1545b (hL : GluedLocal.Statement) (hA : ArgumentConvergenceC2.Statement) : PropertyF.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«PropertyF».«proof» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_PropertyF_proof_b406e2a1545b
