-- Prove2me | Theorems.hex_f6.hex_08.Thm_GlobalTheory_CompanionTheory_TateGamma_isUnit1_inv
-- name    : GlobalTheory.CompanionTheory.TateGamma.isUnit1_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:18:13.956583+00:00
-- url     : https://prove2.me/theorems/f60891e9-8b86-5bd4-9a36-a1aef7ac8604
-- title:
--   Tate Gamma: is Unit1 inv
-- statement:
--   The Tate Gamma construction uses the is Unit1 inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergGammaFactor.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergGammaFactor.lean#L15-L17

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_48.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergGammaFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.LocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TateGamma
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem GlobalTheory.CompanionTheory.TateGamma.isUnit1_inv {c : Fˣ →* ℂˣ} (hc : Ad3.IsUnit1 c) : Ad3.IsUnit1 c⁻¹ := by sorry
