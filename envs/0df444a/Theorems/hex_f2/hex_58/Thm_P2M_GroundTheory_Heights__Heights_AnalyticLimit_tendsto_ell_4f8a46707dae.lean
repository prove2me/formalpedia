-- Prove2me | Theorems.hex_f2.hex_58.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_tendsto_ell_4f8a46707dae
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_tendsto_ell_4f8a46707dae
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T07:07:17.861393+00:00
-- url     : https://prove2.me/theorems/f2584c78-73a8-40bc-99fd-95aaf953e7b9
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit tendsto ell 4f8a46707dae: P2 M Ground Theory Heights  Heights Analytic Limit tendsto ell 4f8a46707dae
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit tendsto ell 4f8a46707dae construction uses the P2 M Ground Theory Heights  Heights Analytic Limit tendsto ell 4f8a46707dae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/ConvergenceRate.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/ConvergenceRate.lean#L22-L23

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

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_tendsto_ell_4f8a46707dae : Tendsto ell (𝓝[>] 0) atTop := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«tendsto_ell» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_tendsto_ell_4f8a46707dae
