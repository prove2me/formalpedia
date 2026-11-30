-- Prove2me | Theorems.hex_e9.hex_02.Thm_GlobalTheory_CompanionTheory_Ar_Flat_LocalLog_iter_differentiableOn
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.LocalLog.iter_differentiableOn
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:43:54.558923+00:00
-- url     : https://prove2.me/theorems/e9028876-6851-4eed-b46e-80e8974ac9aa
-- title:
--   Local Log: iter differentiable On
-- statement:
--   The Local Log construction uses the iter differentiable On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IterDifferentiableOn.lean#L54-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IterDifferentiableOn.lean#L54-L69

import Mathlib
import Definitions.hex_46.hex_99.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IterDifferentiableOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Filter Topology Metric
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.LocalLog

theorem GlobalTheory.CompanionTheory.Ar.Flat.LocalLog.iter_differentiableOn {B V : Type} [NormedAddCommGroup B] [NormedSpace ℂ B]
    [NormedAddCommGroup V] [NormedSpace ℂ V] (b₀ : B) (h : B × V → V) (ρ : ℝ)
    (hd : DifferentiableOn ℂ h (ball b₀ ρ ×ˢ ball (0 : V) ρ))
    (hcontr : ∀ b ∈ ball b₀ ρ, ∀ s ∈ ball (0 : V) ρ, ‖h (b, s)‖ ≤ 3 / 5 * ‖s‖) (k : ℕ) :
    DifferentiableOn ℂ (iter h k) (ball b₀ ρ ×ˢ ball (0 : V) ρ) := by sorry
