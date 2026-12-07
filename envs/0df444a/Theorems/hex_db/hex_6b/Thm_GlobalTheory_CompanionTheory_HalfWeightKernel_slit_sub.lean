-- Prove2me | Theorems.hex_db.hex_6b.Thm_GlobalTheory_CompanionTheory_HalfWeightKernel_slit_sub
-- name    : GlobalTheory.CompanionTheory.HalfWeightKernel.slit_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:01:42.225027+00:00
-- url     : https://prove2.me/theorems/db6b35b0-3089-5442-81f0-87f2959648c1
-- title:
--   Half Weight Kernel: slit sub
-- statement:
--   The Half Weight Kernel construction uses the slit sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SummableOneAddSq.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SummableOneAddSq.lean#L15-L16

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

theorem GlobalTheory.CompanionTheory.HalfWeightKernel.slit_sub {y : ℝ} (hy : 0 < y) (x : ℝ) : (y : ℂ) - I * x ∈ slitPlane := by sorry
