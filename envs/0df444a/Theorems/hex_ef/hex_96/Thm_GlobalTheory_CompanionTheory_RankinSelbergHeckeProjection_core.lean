-- Prove2me | Theorems.hex_ef.hex_96.Thm_GlobalTheory_CompanionTheory_RankinSelbergHeckeProjection_core
-- name    : GlobalTheory.CompanionTheory.RankinSelbergHeckeProjection.core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:16:25.264478+00:00
-- url     : https://prove2.me/theorems/ef96d12b-b515-5b3a-9414-141b4c60d6a3
-- title:
--   Rankin Selberg Hecke Projection: core
-- statement:
--   The Rankin Selberg Hecke Projection construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckeProjectionEigenform.lean#L17-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HeckeProjectionEigenform.lean#L17-L53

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

theorem GlobalTheory.CompanionTheory.RankinSelbergHeckeProjection.core {G : Type*} [Group G] (P : G → G → ℂ) (cd : G → ℂ) (K : Subgroup G) (h : G)
    (hI : ∀ t u u', cd t * P (t * u) (t * u') = P u u')
    (hR1 : ∀ κ ∈ K, ∀ u u', P (u * κ) u' = P u u')
    (hR2 : ∀ κ ∈ K, ∀ u u', P u (u' * κ) = P u u')
    (hcd : ∀ κ ∈ K, cd κ = 1)
    (hcomm : ∀ κ ∈ K, κ * h = h * κ)
    {ι : Type*} (B : Finset ι) (t : ι → G) (t₀ t' w : G) (κ : ι → G)
    (hκ : ∀ b ∈ B, κ b ∈ K) (ht : ∀ b ∈ B, t b = κ b * t₀) (hw : w ∈ K) (ht' : t' = w * t₀ * w⁻¹)
    (lam lam' e : ℂ)
    (hs1 : ∑ b ∈ B, P (t b) h + P t' h = lam * P 1 h)
    (hs2 : ∑ b ∈ B, P 1 (h * t b) + P 1 (h * t') = lam' * P 1 h)
    (hz : P 1 (t₀⁻¹ * h) = e * P 1 (h * t'))
    (h0 : P 1 h ≠ 0) : lam = cd t₀⁻¹ * e * lam' := by sorry
