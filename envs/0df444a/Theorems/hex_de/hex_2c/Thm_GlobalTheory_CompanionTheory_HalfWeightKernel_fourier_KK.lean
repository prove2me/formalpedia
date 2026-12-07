-- Prove2me | Theorems.hex_de.hex_2c.Thm_GlobalTheory_CompanionTheory_HalfWeightKernel_fourier_KK
-- name    : GlobalTheory.CompanionTheory.HalfWeightKernel.fourier_KK
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:18.873569+00:00
-- url     : https://prove2.me/theorems/de2cea70-c860-5c7a-b5c4-52afefe98cb0
-- title:
--   Half Weight Kernel: fourier KK
-- statement:
--   The Half Weight Kernel construction uses the fourier KK property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SummableOneAddSq.lean#L67-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SummableOneAddSq.lean#L67-L86

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_67.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableOneAddSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
open Complex MeasureTheory Filter Asymptotics
open scoped FourierTransform Real
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfWeightKernel

theorem GlobalTheory.CompanionTheory.HalfWeightKernel.fourier_KK (α β : ℂ) {y : ℝ} (hy : 0 < y) (ξ : ℝ) :
    𝓕 (KK α β y) ξ = (y : ℂ) ^ (1 - α - β) * Phi α β (ξ * y) := by sorry
