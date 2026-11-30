-- Prove2me | Theorems.hex_f0.hex_47.Thm_GlobalTheory_T_holomorphic_param_integral
-- name    : GlobalTheory.T.holomorphic_param_integral
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:26:31.294194+00:00
-- url     : https://prove2.me/theorems/f04711cd-a3e6-4626-befb-dbeb9dc0c96f
-- title:
--   T: holomorphic param integral
-- statement:
--   The T construction uses the holomorphic param integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicParamIntegralStatement.lean#L6-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicParamIntegralStatement.lean#L6-L12

import Mathlib
import Definitions.hex_4b.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicParamIntegral
import Mathlib
import Definitions.hex_2e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicParamIntegralStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.holomorphic_param_integral : ∀ {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (θ : β → α → ℂ) (H : ℂ → α → ℂ) (s₀ : ℂ) (r M : ℝ),
    (∀ s ∈ Metric.ball s₀ r, AEStronglyMeasurable (fun p : β × α => θ p.1 p.2 * H s p.2) (ν.prod μ)) →
    (∀ a, DifferentiableOn ℂ (fun s => H s a) (Metric.ball s₀ r)) →
    (∀ s ∈ Metric.ball s₀ r, ∀ b a, ‖θ b a * H s a‖ ≤ M) →
    DifferentiableOn ℂ (fun s => ∫ b, ∫ a, θ b a * H s a ∂μ ∂ν) (Metric.ball s₀ r) := by sorry
