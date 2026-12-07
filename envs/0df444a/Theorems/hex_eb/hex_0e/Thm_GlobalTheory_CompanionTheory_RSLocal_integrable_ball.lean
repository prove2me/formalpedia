-- Prove2me | Theorems.hex_eb.hex_0e.Thm_GlobalTheory_CompanionTheory_RSLocal_integrable_ball
-- name    : GlobalTheory.CompanionTheory.RSLocal.integrable_ball
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:15:27.941745+00:00
-- url     : https://prove2.me/theorems/eb0e114c-f2c6-5843-96f0-df4c411e38ab
-- title:
--   RSLocal: integrable ball
-- statement:
--   The RSLocal construction uses the integrable ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLocalSecond.lean#L177-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLocalSecond.lean#L177-L192

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_c5.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerLocalTateIntegral
import Definitions.hex_72.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLocalSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GroundTheory.LocalField Ad3 Ad3.R
open scoped ValuativeRel ENNReal NNReal Convolution
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSLocal
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.RSLocal.integrable_ball {c : Fˣ →* ℂˣ} (hc : IsUnit1 c) {s : ℂ} (hs : Strip s) (M : ℤ) :
    Integrable (fun τ => (valBall F M : Set F).indicator (fun _ => (1 : ℂ)) τ * chF c⁻¹ (-s) τ)
      (haarIntegers F) := by sorry
