-- Prove2me | Theorems.hex_e7.hex_29.Thm_GlobalTheory_RegSS_SplitRankBound_zpow_sum_eq
-- name    : GlobalTheory.RegSS.SplitRankBound.zpow_sum_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T07:04:50.247707+00:00
-- url     : https://prove2.me/theorems/e7296c28-0f66-424b-a3e3-13557d78a5f0
-- title:
--   Split Rank Bound: zpow sum eq
-- statement:
--   The Split Rank Bound construction uses the zpow sum eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CentralizerSplitRankUpperBound.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CentralizerSplitRankUpperBound.lean#L12-L17

import Mathlib
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_a5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NotCompactOfIdempotent
import Definitions.hex_34.hex_05.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CentralizerSplitRankUpperBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.RegSS
noncomputable section
open Matrix Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.CentralizerTensorForms
open scoped TensorProduct
open GlobalTheory GlobalTheory.RegSS GlobalTheory.RegSS.SplitRankBound

theorem GlobalTheory.RegSS.SplitRankBound.zpow_sum_eq {M : Type} [CommGroup M] (a : M) {ι : Type} (s : Finset ι) (f : ι → ℤ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by sorry
