-- Prove2me | Theorems.hex_ee.hex_31.Thm_GlobalTheory_CompanionTheory_HalfIntegral_hasDerivAt_ee
-- name    : GlobalTheory.CompanionTheory.HalfIntegral.hasDerivAt_ee
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:02:13.464692+00:00
-- url     : https://prove2.me/theorems/ee3197ea-3890-5bda-ab64-2fc095c397b1
-- title:
--   Half Integral: has Deriv At ee
-- statement:
--   The Half Integral construction uses the has Deriv At ee property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelFourierIntegrationByParts.lean#L107-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelFourierIntegrationByParts.lean#L107-L122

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

theorem GlobalTheory.CompanionTheory.HalfIntegral.hasDerivAt_ee (ξ t : ℝ) :
    HasDerivAt (fun u : ℝ => ee (-(ξ * u))) (-(2 * Real.pi * I * ξ) * ee (-(ξ * t))) t := by sorry
