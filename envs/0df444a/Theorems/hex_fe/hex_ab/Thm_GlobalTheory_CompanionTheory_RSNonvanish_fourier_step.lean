-- Prove2me | Theorems.hex_fe.hex_ab.Thm_GlobalTheory_CompanionTheory_RSNonvanish_fourier_step
-- name    : GlobalTheory.CompanionTheory.RSNonvanish.fourier_step
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:15:55.050612+00:00
-- url     : https://prove2.me/theorems/feabeb2d-1f18-5501-8ea4-2c321d53f74e
-- title:
--   RSNonvanish: fourier step
-- statement:
--   The RSNonvanish construction uses the fourier step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLocalNonvanishing.lean#L15-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankinSelbergLocalNonvanishing.lean#L15-L88

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_a7.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLocalNonvanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.R
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped ValuativeRel ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSNonvanish
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]

theorem GlobalTheory.CompanionTheory.RSNonvanish.fourier_step {ψ : AddChar F Circle} (hψ : IsStd ψ) {G : Fˣ → ℂ} (hG : Integrable G (multHaar F))
    (hf : ∀ x : F, ∫ a : Fˣ, G a * (ψ (-((a : F) * x)) : ℂ) ∂multHaar F = 0)
    {M : ℤ} {G0 : ℂ} (h0 : G0 ≠ 0) (hc : ∀ a : Fˣ, (1 - (a : F)) ∈ valBall F M → G a = G0) : False := by sorry
