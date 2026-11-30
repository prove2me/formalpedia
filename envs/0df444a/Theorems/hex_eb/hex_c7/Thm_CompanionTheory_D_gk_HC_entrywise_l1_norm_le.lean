-- Prove2me | Theorems.hex_eb.hex_c7.Thm_CompanionTheory_D_gk_HC_entrywise_l1_norm_le
-- name    : CompanionTheory.D.gk.HC.entrywise_l1_norm_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T16:41:59.460178+00:00
-- url     : https://prove2.me/theorems/ebc72487-df36-5f3c-b5f5-95c1427e9e2a
-- title:
--   HC: entrywise l1 norm le
-- statement:
--   The HC construction uses the entrywise l1 norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/CommutatorAdjointHolds.lean#L273-L281
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/CommutatorAdjointHolds.lean#L273-L281

import Definitions.hex_98.hex_13.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_NilpotentOfPowerTraces
import Definitions.hex_81.hex_09.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_CommutatorAdjointHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology Filter
open scoped InnerProductSpace NNReal ENNReal
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.HC
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}

theorem CompanionTheory.D.gk.HC.entrywise_l1_norm_le (Y : Fin n → Fin n → ℂ) : l1 (Matrix.of Y) ≤ (n : ℝ) ^ 2 * ‖Y‖ := by sorry
