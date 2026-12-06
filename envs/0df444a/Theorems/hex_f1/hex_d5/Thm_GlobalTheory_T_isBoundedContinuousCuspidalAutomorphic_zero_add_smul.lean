-- Prove2me | Theorems.hex_f1.hex_d5.Thm_GlobalTheory_T_isBoundedContinuousCuspidalAutomorphic_zero_add_smul
-- name    : GlobalTheory.T.isBoundedContinuousCuspidalAutomorphic_zero_add_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T19:10:52.508249+00:00
-- url     : https://prove2.me/theorems/f1d591dc-35a7-5279-95c8-fe2ab7380227
-- title:
--   T: is Bounded Continuous Cuspidal Automorphic zero add smul
-- statement:
--   The T construction uses the is Bounded Continuous Cuspidal Automorphic zero add smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsBoundedContinuousCuspidalAutomorphicZeroAddSmuStatement.lean#L6-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsBoundedContinuousCuspidalAutomorphicZeroAddSmuStatement.lean#L6-L8

import Mathlib
import Definitions.hex_52.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsBoundedContinuousCuspidalAutomorphicZeroAddSmu
import Definitions.hex_c9.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumLieCoord
import Definitions.hex_f3.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsBoundedContinuousCuspidalAutomorphicZeroAddSmuStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.JSW
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isBoundedContinuousCuspidalAutomorphic_zero_add_smul : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ), IsBCC (0 : GA E a → ℂ) ∧
    ∀ (c : ℂ) (F G : GA E a → ℂ), IsBCC F → IsBCC G → IsBCC (c • F + G) := by sorry
