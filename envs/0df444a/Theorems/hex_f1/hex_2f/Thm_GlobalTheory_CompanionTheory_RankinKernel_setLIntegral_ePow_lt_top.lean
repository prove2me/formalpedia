-- Prove2me | Theorems.hex_f1.hex_2f.Thm_GlobalTheory_CompanionTheory_RankinKernel_setLIntegral_ePow_lt_top
-- name    : GlobalTheory.CompanionTheory.RankinKernel.setLIntegral_ePow_lt_top
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:15:22.145971+00:00
-- url     : https://prove2.me/theorems/f12f6bb0-faaf-5602-b38c-a200e220cdb1
-- title:
--   Rankin Kernel: set LIntegral e Pow lt top
-- statement:
--   The Rankin Kernel construction uses the set LIntegral e Pow lt top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLocalFourth.lean#L158-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLocalFourth.lean#L158-L161

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_1e.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLocalFourth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField Ad3 Ad3.R
open scoped ValuativeRel ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinKernel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.RankinKernel.setLIntegral_ePow_lt_top (ψ : AddChar F Circle) {a : ℝ} (ha : -1 < a) (n : ℤ) :
    ∫⁻ t in (valBall F n : Set F), ePow a t ∂selfDualMeasure ψ < ∞ := by sorry
