-- Prove2me | Theorems.hex_e2.hex_7f.Thm_GlobalTheory_CompanionTheory_HalfIntegral_integrable_KK_ee
-- name    : GlobalTheory.CompanionTheory.HalfIntegral.integrable_KK_ee
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:00:58.945434+00:00
-- url     : https://prove2.me/theorems/e27fa4b7-1501-5d8d-a061-f5065da856c8
-- title:
--   Half Integral: integrable KK ee
-- statement:
--   The Half Integral construction uses the integrable KK ee property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelFourierIntegrationByParts.lean#L127-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelFourierIntegrationByParts.lean#L127-L132

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_48.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelFourierIntegrationByParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S MeasureTheory Complex Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfIntegral

theorem GlobalTheory.CompanionTheory.HalfIntegral.integrable_KK_ee (α β : ℂ) (h : 1 < (α + β).re) (ξ : ℝ) :
    Integrable fun t : ℝ => KK α β 1 t * ee (-(ξ * t)) := by sorry
