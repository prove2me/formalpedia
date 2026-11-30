-- Prove2me | Theorems.hex_e8.hex_ff.Thm_GlobalTheory_HeckeFamilyMatrices_Par_coeff_eichler_period
-- name    : GlobalTheory.HeckeFamilyMatrices.Par.coeff_eichler_period
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:41:53.317673+00:00
-- url     : https://prove2.me/theorems/e8ff6d47-d495-5f37-938d-469f41bd76bf
-- title:
--   Par: coeff eichler period
-- statement:
--   The Par construction uses the coeff eichler period property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CuspidalOfEichlerPeriodSubConjMemCoboundaries.lean#L84-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CuspidalOfEichlerPeriodSubConjMemCoboundaries.lean#L84-L106

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_89.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerPeriodCocycleMemCocyclesAndEqStatement
import Definitions.hex_dc.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerIntegralFromISlashChangeOfVariablesStatement
import Definitions.hex_5c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CuspidalOfEichlerPeriodSubConjMemCoboundaries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.Par

theorem GlobalTheory.HeckeFamilyMatrices.Par.coeff_eichler_period (w n : ℕ) (hn : 0 < n) (g : ℍ → ℂ) (hper : Function.Periodic (g ∘ ofComplex) (n : ℝ))
    (hhol : MDiff g) (hbdd : IsBoundedAtImInfty g) :
    (eichler w g (((n : ℤ) : ℝ) +ᵥ UpperHalfPlane.I)).coeff w = n * valueAtInfty g := by sorry
