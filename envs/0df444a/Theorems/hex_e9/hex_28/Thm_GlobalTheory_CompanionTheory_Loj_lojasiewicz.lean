-- Prove2me | Theorems.hex_e9.hex_28.Thm_GlobalTheory_CompanionTheory_Loj_lojasiewicz
-- name    : GlobalTheory.CompanionTheory.Loj.lojasiewicz
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:19:35.36+00:00
-- url     : https://prove2.me/theorems/e9284824-5036-4ebc-ae77-ef70e326d613
-- title:
--   Loj: lojasiewicz
-- statement:
--   The Loj construction uses the lojasiewicz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LojasiewiczInequalityAnalytic.lean#L112-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LojasiewiczInequalityAnalytic.lean#L112-L250

import Mathlib
import Definitions.hex_fc.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LojasiewiczInequalityAnalytic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Loj
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem GlobalTheory.CompanionTheory.Loj.lojasiewicz (e : ℕ) (f g : (Fin e → ℂ) → ℂ) (x : Fin e → ℂ) (hf : AnalyticAt ℂ f x)
    (hg : AnalyticAt ℂ g x) (hfg : ∀ᶠ y in 𝓝 x, g y = 0 → f y = 0) :
    ∃ (N : ℕ) (C : ℝ), 0 < N ∧ ∀ᶠ y in 𝓝 x, ‖f y‖ ^ N ≤ C * ‖g y‖ := by sorry
