-- Prove2me | Theorems.hex_fa.hex_79.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_SystemIndependence_mIntegrable_const_mul_9343a169a8aa
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_SystemIndependence_mIntegrable_const_mul_9343a169a8aa
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:17:39.926981+00:00
-- url     : https://prove2.me/theorems/fa79fa19-2c38-4de5-be7c-6eb55c9913c8
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit System Independence m Integrable const mul 9343a169a8aa: P2 M Ground Theory Heights  Heights Analytic Limit System Independence m Integrable const mu
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit System Independence m Integrable const mul 9343a169a8aa construction uses the P2 M Ground Theory Heights  Heights Analytic Limit System Independence m Integrable const mul 9343a169a8aa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/SystemIndependence.lean#L29-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/SystemIndependence.lean#L29-L32

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_61.hex_a3.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCEqZeroOfEventuallyEqZero
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_e8.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StDivisorNull
import Definitions.hex_ae.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StProductBounds
import Definitions.hex_a0.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_SystemIndependence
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
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt MIntegrable)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData ell errE)
noncomputable section
open GroundTheory.Heights₂.Heights.AnalyticLimit.SystemIndependence
variable {D : ℕ} {X : Type} [TopologicalSpace X]

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_SystemIndependence_mIntegrable_const_mul_9343a169a8aa (A : FinHolAtlas D X) (Φ : Fin D → LocPot X) (c : ℝ) {f : X → ℝ}
    (hf : MIntegrable A Φ f) : MIntegrable A Φ (fun x => c * f x) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«SystemIndependence».«mIntegrable_const_mul» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_SystemIndependence_mIntegrable_const_mul_9343a169a8aa
