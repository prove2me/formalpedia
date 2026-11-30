-- Prove2me | Theorems.hex_f6.hex_7f.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_Fwd_Sset_mul_mem_iff
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.S0.Fwd.Sset_mul_mem_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:41:49.24241+00:00
-- url     : https://prove2.me/theorems/f67f6302-e88c-57f0-a86d-cace5f26604c
-- title:
--   Fwd: Sset mul mem iff
-- statement:
--   The Fwd construction uses the Sset mul mem iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/ReproducingKernels/MeasurableIndicatorNormSq.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/ReproducingKernels/MeasurableIndicatorNormSq.lean#L28-L32

import Definitions.hex_84.hex_ac.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_ReproCoreStatement
import Definitions.hex_36.hex_9b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_MeasurableIndicatorNormSq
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
open scoped InnerProductSpace ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.S0 ReciprocityTheory.ChartRestriction.DS.Lap.S0.Fwd
open Formalism.QuantumDeterminants

theorem ReciprocityTheory.ChartRestriction.DS.Lap.S0.Fwd.Sset_mul_mem_iff (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ) (s x : Mat k r)
    (hs : s ∈ Sset k r z) : s * x ∈ UH (Hpk k r) ↔ x ∈ UH (Hpk k r) := by sorry
