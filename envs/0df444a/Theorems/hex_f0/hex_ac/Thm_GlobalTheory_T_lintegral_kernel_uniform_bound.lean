-- Prove2me | Theorems.hex_f0.hex_ac.Thm_GlobalTheory_T_lintegral_kernel_uniform_bound
-- name    : GlobalTheory.T.lintegral_kernel_uniform_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:48:57.427622+00:00
-- url     : https://prove2.me/theorems/f0aca8de-0891-5ab9-9e3f-138768b26ba3
-- title:
--   T: lintegral kernel uniform bound
-- statement:
--   The T construction uses the lintegral kernel uniform bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralKernelUniformBoundStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralKernelUniformBoundStatement.lean#L7-L8

import Mathlib
import Definitions.hex_4a.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralKernelUniformBound
import Mathlib
import Definitions.hex_d2.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Kern
import Definitions.hex_52.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralKernelUniformBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GlobalTheory.CompanionTheory.MajC Ad3.K.LC Ad3.K.LC.B
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lintegral_kernel_uniform_bound : ∀ s : ℝ, 0 < s → ∃ K : ℝ, 0 ≤ K ∧ ∀ T₀ : ℝ, 0 < T₀ → ∫⁻ z : ℂ, ENNReal.ofReal (kern s T₀ z) ≤ ENNReal.ofReal K := by sorry
