-- Prove2me | Theorems.hex_de.hex_bc.Thm_GlobalTheory_T_polydisc_poisson_smooth
-- name    : GlobalTheory.T.polydisc_poisson_smooth
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:32:21.435084+00:00
-- url     : https://prove2.me/theorems/debc88aa-ce31-5f0e-9223-1a92964d4d85
-- title:
--   T: polydisc poisson smooth
-- statement:
--   The T construction uses the polydisc poisson smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/PolydiscPoissonSmoothStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/PolydiscPoissonSmoothStatement.lean#L7-L8

import Mathlib
import Definitions.hex_94.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PolydiscPoissonSmooth
import Definitions.hex_97.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IntegralAngMeas
import Definitions.hex_7f.hex_63.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PolydiscPoissonSmoothStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar.PB.Flat
open scoped ContDiff
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.polydisc_poisson_smooth : ∀ (n : ℕ) (ρ : ℝ) (h : (Fin n → ℂ) → ℝ), 0 < ρ → Continuous (fun θ : Fin n → ℝ => h (torusPt ρ θ)) → ContDiffOn ℝ ∞ (polyPoisson ρ h) (Metric.ball 0 ρ) := by sorry
