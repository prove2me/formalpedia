-- Prove2me | Theorems.hex_fd.hex_74.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_DecRepro_hasDerivAt_exp_neg
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecRepro.hasDerivAt_exp_neg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:42:00.866362+00:00
-- url     : https://prove2.me/theorems/fd74e116-47f9-560c-86c0-b3f044a90fd7
-- title:
--   Dec Repro: has Deriv At exp neg
-- statement:
--   The Dec Repro construction uses the has Deriv At exp neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/ReproducingKernels/DecRepro.lean#L16-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/ReproducingKernels/DecRepro.lean#L16-L23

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
open scoped Matrix.Norms.Operator

theorem ReciprocityTheory.ChartRestriction.DS.Lap.S0.DecRepro.hasDerivAt_exp_neg (X : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (((-t : ℝ) : ℂ) • X))
      (-(X * NormedSpace.exp (((-t : ℝ) : ℂ) • X))) t := by sorry
