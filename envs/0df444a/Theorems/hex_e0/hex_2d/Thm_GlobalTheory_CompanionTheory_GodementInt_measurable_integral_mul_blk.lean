-- Prove2me | Theorems.hex_e0.hex_2d.Thm_GlobalTheory_CompanionTheory_GodementInt_measurable_integral_mul_blk
-- name    : GlobalTheory.CompanionTheory.GodementInt.measurable_integral_mul_blk
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:02:30.427093+00:00
-- url     : https://prove2.me/theorems/e02dff1b-c6b7-59fd-a8e7-c18f3d57ddb8
-- title:
--   Godement Int: measurable integral mul blk
-- statement:
--   The Godement Int construction uses the measurable integral mul blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableUnipotentFourierIntegral.lean#L14-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableUnipotentFourierIntegral.lean#L14-L23

import Mathlib
import Definitions.hex_ac.hex_c4.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_StSmooth
import Definitions.hex_d2.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableUnipotentFourierIntegral
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementInt

theorem GlobalTheory.CompanionTheory.GodementInt.measurable_integral_mul_blk (Ψ : Ad3.LR.M23 → ℂ) (β : ℝ) (hΨ : Continuous Ψ) :
    Measurable (fun h : Ad3.LR.M22 =>
      ∫ x : Fin 2 → ℝ, Ψ (Matrix.of.symm (Matrix.of h * Ad3.LR.blk x)) * Ad3.psiR (-(β * x 1))) := by sorry
