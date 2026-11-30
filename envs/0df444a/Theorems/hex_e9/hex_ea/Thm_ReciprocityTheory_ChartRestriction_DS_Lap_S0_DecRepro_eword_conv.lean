-- Prove2me | Theorems.hex_e9.hex_ea.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_DecRepro_eword_conv
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecRepro.eword_conv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:59:24.551401+00:00
-- url     : https://prove2.me/theorems/e9eada8b-8a39-50d9-b5db-8c5399042263
-- title:
--   Dec Repro: eword conv
-- statement:
--   The Dec Repro construction uses the eword conv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/ReproducingKernels/DecRepro.lean#L128-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/ReproducingKernels/DecRepro.lean#L128-L160

import Definitions.hex_7d.hex_d0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_IfaceSt
import Definitions.hex_fd.hex_42.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_ConjTransposeEqOfInG
import Definitions.hex_8a.hex_7d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_DecRepro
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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.S0 ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecRepro
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {ε : Fin n → Bool}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecRepro.eword_conv (ν : Measure (S7.UJ ε)) [ν.IsHaarMeasure] {β φ f : Matrix (Fin n) (Fin n) ℂ → ℂ}
    (hβ : ContDiff ℝ (⊤ : ℕ∞) β) (hβc : HasCompactSupport β) (hφ : ContinuousOn φ (UJset ε))
    (hf : ∀ g ∈ UJset ε, f g = ∫ y, β (S7.toM y) * φ (g * S7.toM y) ∂ν) (w : List (Fin n × Fin n)) :
    ∃ βw : Matrix (Fin n) (Fin n) ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) βw ∧ HasCompactSupport βw ∧
      ∀ g ∈ UJset ε, Formalism.REAL.Eword ε w f g = ∫ y, βw (S7.toM y) * φ (g * S7.toM y) ∂ν := by sorry
