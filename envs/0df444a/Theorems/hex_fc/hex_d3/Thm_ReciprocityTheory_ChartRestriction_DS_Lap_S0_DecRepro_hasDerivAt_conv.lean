-- Prove2me | Theorems.hex_fc.hex_d3.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_DecRepro_hasDerivAt_conv
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecRepro.hasDerivAt_conv
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:42:01.507136+00:00
-- url     : https://prove2.me/theorems/fcd36b2a-f0fa-55bc-9b87-4bea743459be
-- title:
--   Dec Repro: has Deriv At conv
-- statement:
--   The Dec Repro construction uses the has Deriv At conv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/ReproducingKernels/DecRepro.lean#L62-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/ReproducingKernels/DecRepro.lean#L62-L126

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

theorem ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecRepro.hasDerivAt_conv (ν : Measure (S7.UJ ε)) [ν.IsHaarMeasure] {β φ : Matrix (Fin n) (Fin n) ℂ → ℂ}
    (hβ : ContDiff ℝ (⊤ : ℕ∞) β) (hβc : HasCompactSupport β) (hφ : ContinuousOn φ (UJset ε))
    {g X : Matrix (Fin n) (Fin n) ℂ} (hg : g ∈ UJset ε) (hX : inG ε X) :
    HasDerivAt (fun t : ℝ => ∫ y, β (S7.toM y) *
        φ (g * NormedSpace.exp ((t : ℂ) • X) * S7.toM y) ∂ν)
      (∫ y, kerD β X (S7.toM y) * φ (g * S7.toM y) ∂ν) 0 := by sorry
