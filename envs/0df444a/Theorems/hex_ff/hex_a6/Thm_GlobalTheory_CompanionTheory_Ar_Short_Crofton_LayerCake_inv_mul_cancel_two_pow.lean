-- Prove2me | Theorems.hex_ff.hex_a6.Thm_GlobalTheory_CompanionTheory_Ar_Short_Crofton_LayerCake_inv_mul_cancel_two_pow
-- name    : GlobalTheory.CompanionTheory.Ar.Short.Crofton.LayerCake.inv_mul_cancel_two_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:02:07.210281+00:00
-- url     : https://prove2.me/theorems/ffa6608c-1f37-553d-8480-5597b9b69d03
-- title:
--   Layer Cake: inv mul cancel two pow
-- statement:
--   The Layer Cake construction uses the inv mul cancel two pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/RandomSetSumExpectation.lean#L109-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/RandomSetSumExpectation.lean#L109-L110

import Mathlib
import Definitions.hex_3c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsScaleStable
import Definitions.hex_cd.hex_03.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RandomSetSumExpectation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix GlobalTheory.CompanionTheory.Ar.Short.Crofton
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Short GlobalTheory.CompanionTheory.Ar.Short.Crofton GlobalTheory.CompanionTheory.Ar.Short.Crofton.LayerCake

theorem GlobalTheory.CompanionTheory.Ar.Short.Crofton.LayerCake.inv_mul_cancel_two_pow (k : ℕ) (x : ℝ≥0∞) : (2 ^ k : ℝ≥0∞)⁻¹ * (2 ^ k * x) = x := by sorry
