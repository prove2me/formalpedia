-- Prove2me | Theorems.hex_dd.hex_f0.Thm_GlobalTheory_WeightSum_weight_sum_mem
-- name    : GlobalTheory.WeightSum.weight_sum_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:43:39.484121+00:00
-- url     : https://prove2.me/theorems/ddf04fda-d6a1-4137-bd82-878846ab7d7c
-- title:
--   Weight Sum: weight sum mem
-- statement:
--   The Weight Sum construction uses the weight sum mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ScalarWeightSum.lean#L30-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ScalarWeightSum.lean#L30-L39

import Mathlib
import Definitions.hex_e8.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ScalarWeightSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.WeightSum

theorem GlobalTheory.WeightSum.weight_sum_mem {E : Type} [AddCommGroup E] [Module ℂ E] (V : Submodule ℂ E) {ι : Type}
    (S : Finset ι) (w : ι → ℤ) (f : ι → E)
    (h : ∀ z : ℂ, ‖z‖ = (1 : ℝ) → ∑ s ∈ S, z ^ w s • f s ∈ V) :
    ∑ s ∈ S, ((w s : ℤ) : ℂ) • f s ∈ V := by sorry
