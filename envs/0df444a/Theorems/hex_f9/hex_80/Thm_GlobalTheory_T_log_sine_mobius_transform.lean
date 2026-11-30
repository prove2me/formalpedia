-- Prove2me | Theorems.hex_f9.hex_80.Thm_GlobalTheory_T_log_sine_mobius_transform
-- name    : GlobalTheory.T.log_sine_mobius_transform
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:29:25.745738+00:00
-- url     : https://prove2.me/theorems/f9806222-12e5-5c97-80d9-0e8f60c4291b
-- title:
--   T: log sine mobius transform
-- statement:
--   The T construction uses the log sine mobius transform property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsHolomorphicNormalFrameStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ExistsHolomorphicNormalFrameStatement.lean#L7-L8

import Mathlib
import Definitions.hex_b9.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsHolomorphicNormalFrame
import Definitions.hex_4b.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_InFlagDomainOne
import Definitions.hex_fe.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsHolomorphicNormalFrameStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.CompanionTheory.Ar.PB
open scoped ComplexOrder
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.log_sine_mobius_transform : ∀ (G g : Matrix (Fin 2) (Fin 2) ℂ), G.PosDef → IsUnit g.det → (gᴴ * G * g).PosDef ∧ (∀ a : ℂ, g 0 0 + g 0 1 * a ≠ 0 → xiPot (gᴴ * G * g) a = xiPot G ((g 1 0 + g 1 1 * a) / (g 0 0 + g 0 1 * a)) - 2 * Real.log ‖g 0 0 + g 0 1 * a‖ + Real.log ‖g.det‖) ∧ ∀ a₀ a₁ : ℂ, g 0 0 + g 0 1 * a₀ ≠ 0 → g 0 0 + g 0 1 * a₁ ≠ 0 → logSin (gᴴ * G * g) a₀ a₁ = logSin G ((g 1 0 + g 1 1 * a₀) / (g 0 0 + g 0 1 * a₀)) ((g 1 0 + g 1 1 * a₁) / (g 0 0 + g 0 1 * a₁)) := by sorry
