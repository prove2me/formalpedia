-- Prove2me | Theorems.hex_e9.hex_47.Thm_AnalyticReference_An_H_tame_of_smooth
-- name    : AnalyticReference.An.H.tame_of_smooth
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:07:51.702129+00:00
-- url     : https://prove2.me/theorems/e947040d-150b-5ce6-901a-a1eef2f4a8e4
-- title:
--   H: tame of smooth
-- statement:
--   The H construction uses the tame of smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/ContDiffAtLogNorm.lean#L138-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/ContDiffAtLogNorm.lean#L138-L165

import Definitions.hex_f1.hex_23.Def_Development_WeilBound_CoreStatements_CentralCharts_PshAt0
import Definitions.hex_55.hex_a3.Def_Development_WeilBound_CoreStatements_CentralCharts_ContDiffAtLogNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AnalyticReference AnalyticReference.An AnalyticReference.An.H
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.CompanionTheory.Ar Filter Topology
variable {n a : ℕ} {f g : (Fin n → ℂ) → ℝ}

theorem AnalyticReference.An.H.tame_of_smooth (a : ℕ) (hf : ∀ᶠ t in 𝓝 (0 : Fin n → ℂ), ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f t) :
    Tame a f := by sorry
