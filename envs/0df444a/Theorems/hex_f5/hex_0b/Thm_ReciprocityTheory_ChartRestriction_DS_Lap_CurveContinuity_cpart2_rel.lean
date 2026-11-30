-- Prove2me | Theorems.hex_f5.hex_0b.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_CurveContinuity_cpart2_rel
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.CurveContinuity.cpart2_rel
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T14:35:17.626777+00:00
-- url     : https://prove2.me/theorems/f50b95a7-8d8a-59f8-9a1f-e00e798775f9
-- title:
--   Curve Continuity: cpart2 rel
-- statement:
--   The Curve Continuity construction uses the cpart2 rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/SmoothMatrixMaps/IntOfBound.lean#L163-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/SmoothMatrixMaps/IntOfBound.lean#L163-L170

import Definitions.hex_93.hex_a1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_ContinuousSecondMatrix
import Definitions.hex_17.hex_89.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_IntOfBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS.Lap.CurveContinuity
open Formalism.QuantumDeterminants
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem ReciprocityTheory.ChartRestriction.DS.Lap.CurveContinuity.cpart2_rel {n : ℕ} (ε : Fin n → Bool) (a b : Fin n) :
    Formalism.REAL.cpart2 ε (Matrix.single b a 1) = ((sg ε a b : ℝ) : ℂ) • Formalism.REAL.cpart2 ε (Matrix.single a b 1) := by sorry
