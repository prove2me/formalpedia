-- Prove2me | Theorems.hex_e0.hex_1a.Thm_GlobalTheory_CompanionTheory_RankinKernel_lintegral_Kc_lt_top
-- name    : GlobalTheory.CompanionTheory.RankinKernel.lintegral_Kc_lt_top
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:15:01.524215+00:00
-- url     : https://prove2.me/theorems/e01aa536-e336-58a9-baf8-9cd6d0c11bf6
-- title:
--   Rankin Kernel: lintegral Kc lt top
-- statement:
--   The Rankin Kernel construction uses the lintegral Kc lt top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLocalFourth.lean#L248-L311
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLocalFourth.lean#L248-L311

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

theorem GlobalTheory.CompanionTheory.RankinKernel.lintegral_Kc_lt_top (ψ : AddChar F Circle) {σ : ℝ} (h0 : 0 < σ) (h1 : σ < 1) (n : ℤ) :
    ∫⁻ q, Kc σ q ∂(((selfDualMeasure ψ).restrict (valBall F n : Set F)).prod
        ((selfDualMeasure ψ).restrict (valBall F n : Set F))).prod
      (((selfDualMeasure ψ).restrict (valBall F n : Set F)).prod
        ((selfDualMeasure ψ).restrict (valBall F n : Set F))) < ∞ := by sorry
