-- Prove2me | Theorems.hex_ef.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMeasure_measurableSet_mcPts_e7ade3797bd2
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMeasure_measurableSet_mcPts_e7ade3797bd2
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:10:26.375299+00:00
-- url     : https://prove2.me/theorems/ef7c0d4f-4e98-5b03-ab25-91ef4ca56c49
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Measure measurable Set mc Pts e7ade3797bd2: P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Measure measurable Set mc Pts
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Measure measurable Set mc Pts e7ade3797bd2 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Measure measurable Set mc Pts e7ade3797bd2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockMeasure.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockMeasure.lean#L28-L32

import Mathlib
import Definitions.hex_fb.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlockMeasure
import Definitions.hex_5f.hex_38.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlockPointNorm
import Definitions.hex_0e.hex_dd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlockOldPartSurj
import Definitions.hex_13.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPrimeZariskiDense
import Definitions.hex_7b.hex_8e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerBlockMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory
open scoped ENNReal
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockMeasure
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMeasure_measurableSet_mcPts_e7ade3797bd2 (P : Ideal (MRing ι)) : MeasurableSet (mcPts P) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PowerBlockMeasure».«measurableSet_mcPts» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMeasure_measurableSet_mcPts_e7ade3797bd2
