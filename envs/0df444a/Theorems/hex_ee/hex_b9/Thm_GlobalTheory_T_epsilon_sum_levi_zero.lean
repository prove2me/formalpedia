-- Prove2me | Theorems.hex_ee.hex_b9.Thm_GlobalTheory_T_epsilon_sum_levi_zero
-- name    : GlobalTheory.T.epsilon_sum_levi_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:20:01.324168+00:00
-- url     : https://prove2.me/theorems/eeb9e47f-608e-4a2c-b928-1acab9ae8ff8
-- title:
--   T: epsilon sum levi zero
-- statement:
--   The T construction uses the epsilon sum levi zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EpsilonSumLeviZeroStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EpsilonSumLeviZeroStatement.lean#L9-L10

import Mathlib
import Definitions.hex_b6.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsilonSumLeviZero
import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_39.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsOfCZero
import Definitions.hex_cb.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsilonSumLeviZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Finset GlobalTheory.Chamber
open scoped InnerProductSpace
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.epsilon_sum_levi_zero : ∀ (k : ℕ) (𝔞 : Submodule ℝ (A0 k)) (S : Finset (SV k)), IsLevi 𝔞 → S ∈ parF 𝔞 ∅ → aP S ≠ 𝔞 → ∀ l ∈ generic k, ∑ P ∈ parP 𝔞 S, eps P S l = 0 := by sorry
