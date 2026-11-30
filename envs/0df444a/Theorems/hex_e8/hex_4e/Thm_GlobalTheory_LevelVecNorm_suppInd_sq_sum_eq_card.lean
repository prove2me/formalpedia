-- Prove2me | Theorems.hex_e8.hex_4e.Thm_GlobalTheory_LevelVecNorm_suppInd_sq_sum_eq_card
-- name    : GlobalTheory.LevelVecNorm.suppInd_sq_sum_eq_card
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:32:03.737881+00:00
-- url     : https://prove2.me/theorems/e84edeb8-db31-504d-9676-b9af6a090bcd
-- title:
--   Level Vec Norm: supp Ind sq sum eq card
-- statement:
--   The Level Vec Norm construction uses the supp Ind sq sum eq card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LowerZeroUpperBlockIndicatorSqSumEqCard.lean#L17-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LowerZeroUpperBlockIndicatorSqSumEqCard.lean#L17-L60

import Mathlib
import Definitions.hex_b9.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SuppInd
import Definitions.hex_a1.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowerZeroUpperBlockIndicatorSqSumEqCard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Classical
open GlobalTheory GlobalTheory.LevelVecNorm

theorem GlobalTheory.LevelVecNorm.suppInd_sq_sum_eq_card : ∀ {k : Type} [CommRing k] {b a : ℕ} (r t : ℕ), b = r + t → a = r → ∀ H : Subgroup (GL (Fin r) k),
    ∑ᶠ z : Matrix (Fin b) (Fin a) k, GlobalTheory.LevelVecNorm.suppInd r H z ^ 2 = (Nat.card H : ℝ) := by sorry
