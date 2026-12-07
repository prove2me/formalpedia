-- Prove2me | Theorems.hex_fa.hex_20.Thm_GlobalTheory_CompanionTheory_RankinSelbergHeckeProjection_hecke_projection_sum_left
-- name    : GlobalTheory.CompanionTheory.RankinSelbergHeckeProjection.hecke_projection_sum_left
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:15:57.818103+00:00
-- url     : https://prove2.me/theorems/fa206d1b-76b9-5a6e-bc76-c9eafa8f43be
-- title:
--   Rankin Selberg Hecke Projection: hecke projection sum left
-- statement:
--   The Rankin Selberg Hecke Projection construction uses the hecke projection sum left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckeProjectionEigenform.lean#L153-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckeProjectionEigenform.lean#L153-L163

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_9f.hex_7c.Def_GroundTheory_AutomorphicForms_GL2_ExistsEqPowMulOfValuationLe
import Definitions.hex_b7.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeProjectionEigenform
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
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 godementSection archSection partialLFunction modPow)
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap Classical
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelbergHeckeProjection
variable {φ : G2 → ℂ} {ω c : HeckeCharacter ℚ}
variable {μ : Measure G2} {𝓕 : Set G2}

theorem GlobalTheory.CompanionTheory.RankinSelbergHeckeProjection.hecke_projection_sum_left {C : ℝ} (hc : Continuous φ) (hb : ∀ g, ‖φ g‖ ≤ C) (hs : μ (𝓕 ∩ band) < ∞)
    {ι : Type*} (B : Finset ι) (t : ι → G2) (t' : G2) (lam : ℂ)
    (hT : ∀ y, ∑ b ∈ B, φ (y * t b) + φ (y * t') = lam * φ y) (u u' : G2) :
    ∑ b ∈ B, Pr μ 𝓕 φ c (u * t b) u' + Pr μ 𝓕 φ c (u * t') u' = lam * Pr μ 𝓕 φ c u u' := by sorry
