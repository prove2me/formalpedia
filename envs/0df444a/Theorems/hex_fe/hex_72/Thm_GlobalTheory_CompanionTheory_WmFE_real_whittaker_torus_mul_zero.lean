-- Prove2me | Theorems.hex_fe.hex_72.Thm_GlobalTheory_CompanionTheory_WmFE_real_whittaker_torus_mul_zero
-- name    : GlobalTheory.CompanionTheory.WmFE.real_whittaker_torus_mul_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:09:04.066876+00:00
-- url     : https://prove2.me/theorems/fe72ceba-9c03-5558-85d2-aeb420aff9a2
-- title:
--   Wm FE: real whittaker torus mul zero
-- statement:
--   The Wm FE construction uses the real whittaker torus mul zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealLocalFunctionalEquation.lean#L95-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealLocalFunctionalEquation.lean#L95-L101

import Mathlib
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_ec.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealLocalFunctionalEquation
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WmFE

theorem GlobalTheory.CompanionTheory.WmFE.real_whittaker_torus_mul_zero (k : ℕ) (g : Matrix (Fin 2) (Fin 2) ℝ) (a : ℝ) (h : ¬ 0 < a * g.det) :
    Wm k (d2 a * g) = 0 := by sorry
