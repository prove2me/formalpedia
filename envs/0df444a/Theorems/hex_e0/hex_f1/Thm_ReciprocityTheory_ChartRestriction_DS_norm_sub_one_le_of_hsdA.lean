-- Prove2me | Theorems.hex_e0.hex_f1.Thm_ReciprocityTheory_ChartRestriction_DS_norm_sub_one_le_of_hsdA
-- name    : ReciprocityTheory.ChartRestriction.DS.norm_sub_one_le_of_hsdA
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T16:05:31.690408+00:00
-- url     : https://prove2.me/theorems/e0f113b4-15a9-5626-8a39-a1080262045d
-- title:
--   DS: norm sub one le of hsd A
-- statement:
--   The DS construction uses the norm sub one le of hsd A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/NormSubOneLeOfHsdA.lean#L216-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/NormSubOneLeOfHsdA.lean#L216-L229

import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_7a.hex_c2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_NormSubOneLeOfHsdA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory Topology
open scoped ContDiff
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ε : Fin n → Bool} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem ReciprocityTheory.ChartRestriction.DS.norm_sub_one_le_of_hsdA {g : Matrix (Fin n) (Fin n) ℂ} {δ : ℝ} (h : hsdA g ≤ δ) :
    ‖g - 1‖ ≤ Real.sqrt δ := by sorry
