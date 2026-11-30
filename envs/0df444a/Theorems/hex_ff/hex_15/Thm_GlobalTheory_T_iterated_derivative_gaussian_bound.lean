-- Prove2me | Theorems.hex_ff.hex_15.Thm_GlobalTheory_T_iterated_derivative_gaussian_bound
-- name    : GlobalTheory.T.iterated_derivative_gaussian_bound
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:29:08.791109+00:00
-- url     : https://prove2.me/theorems/ff152dc8-1856-4929-aa9a-509f586cdc2a
-- title:
--   T: iterated derivative gaussian bound
-- statement:
--   The T construction uses the iterated derivative gaussian bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IteratedDerivativeGaussianBoundStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IteratedDerivativeGaussianBoundStatement.lean#L7-L8

import Mathlib
import Definitions.hex_7d.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedDerivativeGaussianBound
import Mathlib
import Definitions.hex_31.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedDerivativeGaussianBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ComplexOrder
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.iterated_derivative_gaussian_bound : ∀ (f : ℂ → ℂ) (a S : ℝ) (n i : ℕ), Differentiable ℂ f → 0 ≤ a → 1 ≤ n → (∀ t : ℂ, ‖f t‖ ^ 2 ≤ S ^ 2 * Real.exp (n * a * ‖t‖ ^ 2)) → ‖iteratedDeriv i f 0‖ ^ 2 ≤ (√(Real.exp 1 * n * i) ^ i * √a ^ i) ^ 2 * S ^ 2 := by sorry
