-- Prove2me | Theorems.hex_ea.hex_d8.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_N_IsShear_inj
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.Base.N.IsShear.inj
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T09:02:13.472732+00:00
-- url     : https://prove2.me/theorems/ead8c74f-c937-40a5-89ff-79cdd6cf326d
-- title:
--   Is Shear: inj
-- statement:
--   The Is Shear construction uses the inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/OneParameterSubgroups/ExpChart.lean#L130-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceFoundations/OneParameterSubgroups/ExpChart.lean#L130-L142

import Mathlib
import Definitions.hex_6a.hex_d6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_OneParameterSubgroups_ExpChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Base ReciprocityTheory.ChartRestriction.DS.Lap.Base.N
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
variable {F : ℕ → Submodule ℝ A} {L : ℕ} {f g : A → A}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.Base.N.IsShear.inj (hF : IsFil F L) (hf : IsShear F f) {x y : A} (hx : x ∈ F 0) (hy : y ∈ F 0)
    (h : f x = f y) : x = y := by sorry
