-- Prove2me | Theorems.hex_f3.hex_46.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_tendsto_nearBound_0ff4a8ade393
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_tendsto_nearBound_0ff4a8ade393
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:15:32.402704+00:00
-- url     : https://prove2.me/theorems/f3462b45-941c-5e30-85f0-2994c401565d
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit Green Mass Error tendsto near Bound 0ff4a8ade393: P2 M Ground Theory Heights  Heights Analytic Limit Green Mass Error tendsto near Bound 0ff4a8ade393
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit Green Mass Error tendsto near Bound 0ff4a8ade393 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit Green Mass Error tendsto near Bound 0ff4a8ade393 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PGreenMassError.lean#L101-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PGreenMassError.lean#L101-L113

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_61.hex_a3.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCEqZeroOfEventuallyEqZero
import Definitions.hex_c9.hex_6f.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PLCurveA
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_fe.hex_e2.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasureA
import Definitions.hex_63.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_GreenMassError
import Definitions.hex_a0.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_SystemIndependence
import Definitions.hex_02.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceRate
import Definitions.hex_b5.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PGreenMassError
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
open MeasureTheory Filter Topology
open ReciprocityTheory.AnForm (levi)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsPosPot HoloMap mInt MIntegrable)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (ell errE)
noncomputable section
open GroundTheory.Heights₂.Heights.AnalyticLimit.GreenMassError

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_tendsto_nearBound_0ff4a8ade393 (C : ℝ) : Tendsto (nearBound C) (𝓝[>] 0) (𝓝 0) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«GreenMassError».«tendsto_nearBound» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_tendsto_nearBound_0ff4a8ade393
