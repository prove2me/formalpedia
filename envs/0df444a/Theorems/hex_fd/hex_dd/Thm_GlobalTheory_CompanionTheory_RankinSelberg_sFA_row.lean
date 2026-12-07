-- Prove2me | Theorems.hex_fd.hex_dd.Thm_GlobalTheory_CompanionTheory_RankinSelberg_sFA_row
-- name    : GlobalTheory.CompanionTheory.RankinSelberg.sFA_row
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:16:36.673456+00:00
-- url     : https://prove2.me/theorems/fddd1382-87e5-5efa-a2cd-e9bf9e53f5d6
-- title:
--   Rankin Selberg: s FA row
-- statement:
--   The Rankin Selberg construction uses the s FA row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ZetaIntegralAbsoluteConvergence.lean#L77-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ZetaIntegralAbsoluteConvergence.lean#L77-L80

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_b0.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZetaIntegralAbsoluteConvergence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory Filter Topology
open GroundTheory.Global GroundTheory.Automorphic
open GroundTheory.Automorphic.Adele2
open Ad3 Ad3.R
open scoped NumberField.AdeleRing
set_option maxSynthPendingDepth 1
set_option synthInstance.maxSize 1000
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelberg

theorem GlobalTheory.CompanionTheory.RankinSelberg.sFA_row (Φ : (Fin 2 → 𝔸[ℚ]) → ℂ) (g : G2) (ξ : Fin 2 → ℚ) :
    sFA Φ (Ad3.R.row ξ (inv2 g)) = adelicFourier2 ℚ Φ ((fun i => algebraMap ℚ 𝔸[ℚ] (rotQ ξ i)) ᵥ*
      ((g⁻¹ : G2) : Matrix (Fin 2) (Fin 2) 𝔸[ℚ])ᵀ) := by sorry
