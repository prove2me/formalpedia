-- Prove2me | Theorems.hex_fd.hex_ea.Thm_GlobalTheory_SingleStatement_main
-- name    : GlobalTheory.SingleStatement.main
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:14:09.131298+00:00
-- url     : https://prove2.me/theorems/fdea5589-a896-4b8a-a09c-a304e7748de8
-- title:
--   Single Statement: main
-- statement:
--   The Single Statement construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ImportsBisTer.lean#L5-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ImportsBisTer.lean#L5-L15

import Mathlib
import Definitions.hex_25.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ImportsBisTer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.SingleStatement

theorem GlobalTheory.SingleStatement.main : ∀ {p : ℕ} [inst : Fact (Nat.Prime p)] {ι : Type} (s : Finset ι) (g : ι → ℂ_[p]) {r : ℝ},
    (0 : ℝ) ≤ r → (∀ k ∈ s, ‖g k‖ ≤ r) → ‖∑ k ∈ s, g k‖ ≤ r := by sorry
