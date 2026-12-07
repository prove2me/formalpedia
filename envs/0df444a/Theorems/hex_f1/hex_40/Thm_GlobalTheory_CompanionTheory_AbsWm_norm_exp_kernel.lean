-- Prove2me | Theorems.hex_f1.hex_40.Thm_GlobalTheory_CompanionTheory_AbsWm_norm_exp_kernel
-- name    : GlobalTheory.CompanionTheory.AbsWm.norm_exp_kernel
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:13:19.752515+00:00
-- url     : https://prove2.me/theorems/f1402eba-5ecd-575c-9b2b-fb734c7694a6
-- title:
--   Abs Wm: norm exp kernel
-- statement:
--   The Abs Wm construction uses the norm exp kernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AbsIntegralTranslatesBound.lean#L21-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AbsIntegralTranslatesBound.lean#L21-L31

import Mathlib
import Definitions.hex_94.hex_ed.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_ComplexMatrixMajorantIntegrable
import Definitions.hex_30.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArchimedeanTateIntegral
import Definitions.hex_ec.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealLocalFunctionalEquation
import Definitions.hex_a9.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsIntegralTranslatesBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex Set
open Ad3 Ad3.LR Ad3.LR.C
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AbsWm
open GlobalTheory.CompanionTheory.WmFE (jj nn)

theorem GlobalTheory.CompanionTheory.AbsWm.norm_exp_kernel (g : Matrix (Fin 2) (Fin 2) ℝ) (a : ℝ) :
    ‖Complex.exp (-2 * Real.pi * I * ((a : ℂ) * nn g / jj g))‖ =
      Real.exp (-(2 * Real.pi * (a * g.det) / normSq (jj g))) := by sorry
