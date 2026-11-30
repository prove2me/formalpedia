-- Prove2me | Theorems.hex_ed.hex_a2.Thm_AnalyticReference_An_Tame_add
-- name    : AnalyticReference.An.Tame.add
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:05:28.028137+00:00
-- url     : https://prove2.me/theorems/eda29b5b-5d75-59ba-bc16-14fa41e12c05
-- title:
--   Tame: add
-- statement:
--   The Tame construction uses the add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/PshAt0LogNorm.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/PshAt0LogNorm.lean#L11-L12

import Definitions.hex_52.hex_e6.Def_Development_WeilBound_CoreStatements_CentralCharts_PshAt0Logdet
import Definitions.hex_0a.hex_9c.Def_Development_WeilBound_CoreStatements_CentralCharts_PshAt0LogNorm
import Theorems.hex_9e.hex_80.Thm_AnalyticReference_An_H_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AnalyticReference AnalyticReference.An
open ReciprocityTheory.AnForm GlobalTheory.CompanionTheory.Ar Filter Topology
variable {n a : ℕ} {f g : (Fin n → ℂ) → ℝ}

theorem AnalyticReference.An.Tame.add (hf : Tame a f) (hg : Tame a g) : Tame a fun t => f t + g t := by sorry
