-- Prove2me | Theorems.hex_e2.hex_0b.Thm_GlobalTheory_T_amplitudeOperatorNorm_finalArithmetic_le
-- name    : GlobalTheory.T.amplitudeOperatorNorm_finalArithmetic_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:23:31.99608+00:00
-- url     : https://prove2.me/theorems/e20b49ba-9e99-497a-b040-21df7c0bbf59
-- title:
--   T: amplitude Operator Norm final Arithmetic le
-- statement:
--   The T construction uses the amplitude Operator Norm final Arithmetic le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AmplitudeOperatorNormFinalArithmeticLeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AmplitudeOperatorNormFinalArithmeticLeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_f8.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeOperatorNormFinalArithmeticLe
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_8f.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmplitudeOperatorNormFinalArithmeticLeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.amplitudeOperatorNorm_finalArithmetic_le : ∀ (k r : ℕ) (H₁ De D : ℝ), 1 ≤ r → 2 * r + 6 ≤ k → 1 ≤ H₁ → 1 ≤ De → 0 < D → ((4 * r : ℝ) ^ (11 * r ^ 2) * De ^ (12 * r ^ 2) * (Real.pi * Real.exp 1 / ((k - 2 - r : ℕ) : ℝ)) ^ (r * (k - 2 - r)) * 4 ^ (k - 2 - r) * ((r + 1) * 4 ^ (24 * r ^ 3 + 1))) * 24 * (r : ℝ) ^ (2 * r) * H₁ ^ (24 * r ^ 3) * De ^ (2 * r) * (2 ^ r / D) ^ (k - 2 - r) ≤ absBd k r H₁ De D := by sorry
