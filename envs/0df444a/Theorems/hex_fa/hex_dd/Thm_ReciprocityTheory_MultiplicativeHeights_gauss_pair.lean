-- Prove2me | Theorems.hex_fa.hex_dd.Thm_ReciprocityTheory_MultiplicativeHeights_gauss_pair
-- name    : ReciprocityTheory.MultiplicativeHeights.gauss_pair
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T11:04:09.509911+00:00
-- url     : https://prove2.me/theorems/fadd6334-df38-4f15-a98f-8ddade619358
-- title:
--   Multiplicative Heights: gauss pair
-- statement:
--   The Multiplicative Heights construction uses the gauss pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/SJCoreC.lean#L9-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/SemistableReduction/SJCoreC.lean#L9-L117

import Definitions.hex_5e.hex_64.Def_ReciprocityTheory_SemistableReduction_SJCoreB
import Definitions.hex_1f.hex_cc.Def_ReciprocityTheory_SemistableReduction_SJCoreC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.MultiplicativeHeights
open MeasureTheory Metric Set Real

theorem ReciprocityTheory.MultiplicativeHeights.gauss_pair {n : ℕ} (hn : 0 < n) (c : EuclideanSpace ℂ (Fin n)) (hc : c ≠ 0) :
    ∃ s : ℝ, 0 < s ∧
      Integrable (fun x : EuclideanSpace ℂ (Fin n) ↦
        log ‖∑ i, WithLp.ofLp c i * WithLp.ofLp x i‖ * exp (-‖x‖ ^ 2)) ∧
      ∫ x : EuclideanSpace ℂ (Fin n), log ‖∑ i, WithLp.ofLp c i * WithLp.ofLp x i‖ *
        exp (-‖x‖ ^ 2) = s * (gaussLogC ‖c‖ * gaussOneC ^ (n - 1)) ∧
      ∫ x : EuclideanSpace ℂ (Fin n), exp (-‖x‖ ^ 2) = s * gaussOneC ^ n := by sorry
