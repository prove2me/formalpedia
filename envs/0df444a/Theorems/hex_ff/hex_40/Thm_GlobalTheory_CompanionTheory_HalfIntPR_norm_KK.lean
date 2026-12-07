-- Prove2me | Theorems.hex_ff.hex_40.Thm_GlobalTheory_CompanionTheory_HalfIntPR_norm_KK
-- name    : GlobalTheory.CompanionTheory.HalfIntPR.norm_KK
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:39.843909+00:00
-- url     : https://prove2.me/theorems/ff40e910-557e-5379-925a-a7509659d1b8
-- title:
--   Half Int PR: norm KK
-- statement:
--   The Half Int PR construction uses the norm KK property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormZInvLe.lean#L61-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormZInvLe.lean#L61-L71

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_6e.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormZInvLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfIntPR
open Complex
open UpperHalfPlane hiding I

theorem GlobalTheory.CompanionTheory.HalfIntPR.norm_KK (α β : ℂ) {Y : ℝ} (hY : 0 < Y) (T : ℝ) (h : α.im = β.im) :
    ‖KK α β Y T‖ = ‖((Y : ℂ) - I * (T : ℂ))‖ ^ (-(α + β).re) := by sorry
