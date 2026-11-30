-- Prove2me | Theorems.hex_f2.hex_cd.Thm_GlobalTheory_IdealBoundedNorm_ncard_absNorm_le
-- name    : GlobalTheory.IdealBoundedNorm.ncard_absNorm_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:04:59.236844+00:00
-- url     : https://prove2.me/theorems/f2cd6f51-528e-47b2-9272-7e560f759f33
-- title:
--   Ideal Bounded Norm: ncard abs Norm le
-- statement:
--   The Ideal Bounded Norm construction uses the ncard abs Norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NcardAbsNormLePowPred.lean#L44-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NcardAbsNormLePowPred.lean#L44-L50

import Mathlib
import Definitions.hex_8c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIdealInClassOfNormLeSqrtDiscr
import Definitions.hex_62.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NcardAbsNormLePowPred
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Finset
open GlobalTheory GlobalTheory.IdealBoundedNorm

theorem GlobalTheory.IdealBoundedNorm.ncard_absNorm_le : ∀ (K : Type) [Field K] [NumberField K] (Y : ℝ), 1 ≤ Y →
    ((({I : Ideal (𝓞 K) | I ≠ ⊥ ∧ (Ideal.absNorm I : ℝ) ≤ Y}).ncard : ℕ) : ℝ)
      ≤ Y * (1 + Real.log Y) ^ Module.finrank ℚ K := by sorry
