-- Prove2me | Theorems.hex_e2.hex_4c.Thm_GlobalTheory_WeightSum_scalar_weight_sum
-- name    : GlobalTheory.WeightSum.scalar_weight_sum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:02:51.872729+00:00
-- url     : https://prove2.me/theorems/e24cda38-9fdb-4bdd-bf3c-3066a28b454a
-- title:
--   Weight Sum: scalar weight sum
-- statement:
--   The Weight Sum construction uses the scalar weight sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ScalarWeightSum.lean#L5-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ScalarWeightSum.lean#L5-L28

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

theorem GlobalTheory.WeightSum.scalar_weight_sum {ι : Type} (S : Finset ι) (w : ι → ℤ) (a : ι → ℂ)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ∑ s ∈ S, z ^ w s * a s = 0) :
    ∑ s ∈ S, (w s : ℂ) * a s = 0 := by sorry
