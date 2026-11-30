-- Prove2me | Theorems.hex_f7.hex_7a.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_tmD_rd_cJ
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.tmD_rd_cJ
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:26:15.602563+00:00
-- url     : https://prove2.me/theorems/f77a2dcd-c3b8-5826-bee0-04ed4ffa6dbe
-- title:
--   Lap: tm D rd c J
-- statement:
--   The Lap construction uses the tm D rd c J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/SmoothMatrixMaps/TmDSingleMulVec.lean#L156-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/SmoothMatrixMaps/TmDSingleMulVec.lean#L156-L161

import Definitions.hex_92.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_TmAContDiffMulLeft
import Definitions.hex_2d.hex_3d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_TmDSingleMulVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped ContDiff InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.tmD_rd_cJ (x₁ y : Fin (2 * r + k + 1) → ℂ) {X g : Mat k r} (hX : Formalism.REAL.inG ε X)
    (hg : Formalism.REAL.inUJ ε g) : Formalism.REAL.Rd X (cJ ε x₁ y) g = cJ ε x₁ (X *ᵥ y) g := by sorry
