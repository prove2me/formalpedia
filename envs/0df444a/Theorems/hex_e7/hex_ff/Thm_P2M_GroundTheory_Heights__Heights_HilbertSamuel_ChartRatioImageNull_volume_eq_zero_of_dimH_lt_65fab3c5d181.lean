-- Prove2me | Theorems.hex_e7.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartRatioImageNull_volume_eq_zero_of_dimH_lt_65fab3c5d181
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartRatioImageNull_volume_eq_zero_of_dimH_lt_65fab3c5d181
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T09:44:03.022721+00:00
-- url     : https://prove2.me/theorems/e7ffee78-96e7-5bb2-a241-a677581b3a86
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Ratio Image Null volume eq zero of dim H lt 65fab3c5d181: P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Ratio Image Null volume eq z
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Ratio Image Null volume eq zero of dim H lt 65fab3c5d181 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Ratio Image Null volume eq zero of dim H lt 65fab3c5d181 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartRatioImageNull.lean#L13-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartRatioImageNull.lean#L13-L29

import Mathlib
import Definitions.hex_4f.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartImageNull
import Definitions.hex_5b.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_Assembly
import Definitions.hex_84.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartRatioImageNull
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
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo Set Filter Topology
open scoped NNReal ENNReal
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartRatioImageNull_volume_eq_zero_of_dimH_lt_65fab3c5d181 {e : ℕ} {S : Set (Fin e → ℂ)}
    (hS : dimH S < 2 * (e : ℝ≥0∞)) : volume S = 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChartRatioImageNull».«volume_eq_zero_of_dimH_lt» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartRatioImageNull_volume_eq_zero_of_dimH_lt_65fab3c5d181
