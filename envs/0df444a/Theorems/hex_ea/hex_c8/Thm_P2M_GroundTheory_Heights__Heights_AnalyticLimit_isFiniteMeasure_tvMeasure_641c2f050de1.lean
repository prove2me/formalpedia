-- Prove2me | Theorems.hex_ea.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_isFiniteMeasure_tvMeasure_641c2f050de1
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_isFiniteMeasure_tvMeasure_641c2f050de1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:16:53.691158+00:00
-- url     : https://prove2.me/theorems/eac8991f-3eef-53df-a0d0-0b0df0f2e686
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit is Finite Measure tv Measure 641c2f050de1: P2 M Ground Theory Heights  Heights Analytic Limit is Finite Measure tv Measure 641c2f050de1
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit is Finite Measure tv Measure 641c2f050de1 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit is Finite Measure tv Measure 641c2f050de1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/ConvergenceRate.lean#L111-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/ConvergenceRate.lean#L111-L119

import Mathlib
import Definitions.hex_f1.hex_f5.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Measure
import Definitions.hex_19.hex_fa.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Partition
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_02.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceRate
import Theorems.hex_0d.hex_02.Thm_ReciprocityTheory_AnForm_M_existsPartition
import Theorems.hex_5f.hex_1f.Thm_ReciprocityTheory_AnForm_M_integral_chartPartMeasure
import Theorems.hex_ce.hex_42.Thm_ReciprocityTheory_AnForm_M_isFiniteMeasure_chartPartMeasure
import Theorems.hex_3b.hex_86.Thm_ReciprocityTheory_AnForm_M_locDensCont
import Theorems.hex_3d.hex_0c.Thm_ReciprocityTheory_AnForm_M_mIntegrableCont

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
open MeasureTheory Filter Topology Set
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt MIntegrable ChartPartition integralWith
  locDens chartPartMeasure integral_chartPartMeasure isFiniteMeasure_chartPartMeasure existsPartition
  locDensCont mIntegrableCont)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (ell errE)
noncomputable section
variable {D : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X]
  [BorelSpace X]

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_isFiniteMeasure_tvMeasure_641c2f050de1 (A : FinHolAtlas D X) (Φ : Fin D → LocPot X)
    (hΦ : ∀ i, IsPotential A (Φ i)) : IsFiniteMeasure (tvMeasure A Φ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«isFiniteMeasure_tvMeasure» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_isFiniteMeasure_tvMeasure_641c2f050de1
