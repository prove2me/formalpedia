-- Prove2me | Theorems.hex_ec.hex_3f.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_Core_shift_mem_UH
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.S0.Core.shift_mem_UH
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:41:29.911039+00:00
-- url     : https://prove2.me/theorems/ec3ff84a-a26c-5ecb-b8d6-ac6983996e19
-- title:
--   Core: shift mem UH
-- statement:
--   The Core construction uses the shift mem UH property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/ReproducingKernels/HpkMulVecMulVec.lean#L113-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/ReproducingKernels/HpkMulVecMulVec.lean#L113-L116

import Definitions.hex_84.hex_ac.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_ReproCoreStatement
import Definitions.hex_99.hex_2b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_IntegralNormSqCoef
import Definitions.hex_60.hex_4e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_HpkMulVecMulVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.S0 ReciprocityTheory.ChartRestriction.DS.Lap.S0.Core
open Formalism.QuantumDeterminants

theorem ReciprocityTheory.ChartRestriction.DS.Lap.S0.Core.shift_mem_UH (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ) (x₀ h m x : Mat k r)
    (hx₀ : x₀ ∈ UH (Hpk k r)) (hh : h ∈ UWset k r z) (hm : m ∈ Nset k r) (hx : x ∈ UH (Hpk k r)) :
    x₀⁻¹ * (h * m * x) ∈ UH (Hpk k r) := by sorry
