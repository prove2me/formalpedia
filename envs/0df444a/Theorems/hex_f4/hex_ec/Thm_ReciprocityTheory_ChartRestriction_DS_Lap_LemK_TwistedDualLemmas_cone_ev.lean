-- Prove2me | Theorems.hex_f4.hex_ec.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_LemK_TwistedDualLemmas_cone_ev
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.LemK.TwistedDualLemmas.cone_ev
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:41:25.621127+00:00
-- url     : https://prove2.me/theorems/f4ecdb29-9cfe-5020-99c3-d24b9893f88f
-- title:
--   Twisted Dual Lemmas: cone ev
-- statement:
--   The Twisted Dual Lemmas construction uses the cone ev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/TensVdApply.lean#L179-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/TensVdApply.lean#L179-L184

import Definitions.hex_d4.hex_3e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_CompRevRev
import Definitions.hex_ff.hex_72.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_TensVdApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK ReciprocityTheory.ChartRestriction.DS.Lap.LemK.TwistedDualLemmas
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
variable {n : ℕ}

theorem ReciprocityTheory.ChartRestriction.DS.Lap.LemK.TwistedDualLemmas.cone_ev (k : Fin n → Fin n → ℕ) (y : Fin n) :
    (∑ a, ∑ b, if a < b then (k a b : ℝ) • root a b else 0) y =
      ∑ a, ∑ b, if a < b then (k a b : ℝ) * root a b y else 0 := by sorry
