-- Prove2me | Theorems.hex_fa.hex_1b.Thm_GlobalTheory_CompanionTheory_AdelicIntegral_eventually_finAt_mem_and_integralGL
-- name    : GlobalTheory.CompanionTheory.AdelicIntegral.eventually_finAt_mem_and_integralGL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:51:26.762983+00:00
-- url     : https://prove2.me/theorems/fa1b25cd-66df-5c8d-affc-d12c346b007f
-- title:
--   Adelic Integral: eventually fin At mem and integral GL
-- statement:
--   The Adelic Integral construction uses the eventually fin At mem and integral GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EventuallyFinAtMemAndIntegralGL.lean#L13-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EventuallyFinAtMemAndIntegralGL.lean#L13-L23

import Mathlib
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_ed.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EventuallyFinAtMemAndIntegralGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdelicIntegral

theorem GlobalTheory.CompanionTheory.AdelicIntegral.eventually_finAt_mem_and_integralGL :
    ∀ (S : Finset Pl) (g₀ : G2) (U : ∀ v : Pl, Set (GL (Fin 2) (Qv v))), (∀ v ∈ S, U v ∈ nhds (finAt v g₀)) →
  (∀ v ∉ S, finAt v g₀ ∈ integralGL (Qv v) 2) →
  ∀ᶠ g in nhds g₀, (∀ v ∈ S, finAt v g ∈ U v) ∧ ∀ v ∉ S, finAt v g ∈ integralGL (Qv v) 2 := by sorry
