-- Prove2me | Theorems.hex_ee.hex_2e.Thm_GlobalTheory_CompanionTheory_RS_key
-- name    : GlobalTheory.CompanionTheory.RS.key
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:10:48.959984+00:00
-- url     : https://prove2.me/theorems/ee2ec158-9350-587f-83c6-a5822ac142fb
-- title:
--   RS: key
-- statement:
--   The RS construction uses the key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FundamentalDomainIntegralCentralInvariance.lean#L81-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FundamentalDomainIntegralCentralInvariance.lean#L81-L97

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_a5.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainIntegralCentralInvariance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.Automorphic
open scoped NumberField.AdeleRing ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RS
open Ad3 Ad3.R

theorem GlobalTheory.CompanionTheory.RS.key {μ : Measure G2} {𝓕 : Set G2} [μ.IsMulLeftInvariant] (hfd : IsFundamentalDomain Gam 𝓕 μ)
    (T : G2 ≃ᵐ G2) (hT : MeasurePreserving T μ μ) (e : Gam ≃ Gam)
    (hs : ∀ (γ : Gam) x, T ((e γ : G2) * x) = (γ : G2) * T x) :
    (∀ F : G2 → ℝ≥0∞, LInv F → ∫⁻ g in 𝓕, F (T g) ∂μ = ∫⁻ g in 𝓕, F g ∂μ) ∧
    ∀ F : G2 → ℂ, LInv F → ∫ g in 𝓕, F (T g) ∂μ = ∫ g in 𝓕, F g ∂μ := by sorry
