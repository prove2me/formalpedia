-- Prove2me | Theorems.hex_f5.hex_cb.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_trace_dMat
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.Base.trace_dMat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T14:32:21.891381+00:00
-- url     : https://prove2.me/theorems/f5cb1968-7132-59d2-b229-1bc6bd841330
-- title:
--   Base: trace d Mat
-- statement:
--   The Base construction uses the trace d Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/MatrixCoeffBoundsImplyBound.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/MatrixCoeffBoundsImplyBound.lean#L18-L20

import Definitions.hex_11.hex_f0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_RaisingLoweringNormIdentities
import Definitions.hex_54.hex_e6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_OneParameterSubgroups_OneParam
import Definitions.hex_fd.hex_42.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_ConjTransposeEqOfInG
import Definitions.hex_30.hex_d8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_MatrixCoeffBoundsImplyBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Base
open ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.Base.trace_dMat (d : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℂ) :
    trace (dMat d * X) = ∑ a, (d a : ℂ) * X a a := by sorry
