-- Prove2me | Theorems.hex_f9.hex_29.Thm_GlobalTheory_TorsionForm_FlatAcyc_setIntegral_fderiv_apply_eq_zero_of_periodic
-- name    : GlobalTheory.TorsionForm.FlatAcyc.setIntegral_fderiv_apply_eq_zero_of_periodic
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:34:16.793864+00:00
-- url     : https://prove2.me/theorems/f929ccc7-a04b-4361-97fd-37e65dbe7cb3
-- title:
--   Flat Acyc: set Integral fderiv apply eq zero of periodic
-- statement:
--   The Flat Acyc construction uses the set Integral fderiv apply eq zero of periodic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SetIntegralFderivApplyEqZeroOfPeriodic.lean#L26-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SetIntegralFderivApplyEqZeroOfPeriodic.lean#L26-L88

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_b5.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralFderivApplyEqZeroOfPeriodic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
set_option autoImplicit false
noncomputable section
open scoped Pointwise
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc

theorem GlobalTheory.TorsionForm.FlatAcyc.setIntegral_fderiv_apply_eq_zero_of_periodic :
    ∀ {g : ℕ} (M : Submodule ℤ (Fl g)) (D : Set (Fl g)), MeasurableSet D → Bornology.IsBounded D →
      IsAddFundamentalDomain M.toAddSubgroup D volume → ∀ (F : Fl g → ℂ), ContDiff ℝ 1 F →
      (∀ l ∈ M, ∀ x, F (x + l) = F x) → ∀ y : Fl g, ∫ x in D, fderiv ℝ F x y = 0 := by sorry
