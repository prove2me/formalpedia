-- Prove2me | Theorems.hex_f8.hex_64.Thm_GlobalTheory_CompanionTheory_HalfIntegral_continuous_KK
-- name    : GlobalTheory.CompanionTheory.HalfIntegral.continuous_KK
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:38.575398+00:00
-- url     : https://prove2.me/theorems/f864c5c9-46d5-56e2-8492-713b1a308a4b
-- title:
--   Half Integral: continuous KK
-- statement:
--   The Half Integral construction uses the continuous KK property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelFourierIntegrationByParts.lean#L44-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/KernelFourierIntegrationByParts.lean#L44-L45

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

theorem GlobalTheory.CompanionTheory.HalfIntegral.continuous_KK (α β : ℂ) : Continuous fun t : ℝ => KK α β 1 t := by sorry
