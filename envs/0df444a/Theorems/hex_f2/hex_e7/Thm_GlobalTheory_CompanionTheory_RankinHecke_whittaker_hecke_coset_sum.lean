-- Prove2me | Theorems.hex_f2.hex_e7.Thm_GlobalTheory_CompanionTheory_RankinHecke_whittaker_hecke_coset_sum
-- name    : GlobalTheory.CompanionTheory.RankinHecke.whittaker_hecke_coset_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:15:56.815299+00:00
-- url     : https://prove2.me/theorems/f2e7b7df-1c7c-5810-8021-c3be9eaf6db5
-- title:
--   Rankin Hecke: whittaker hecke coset sum
-- statement:
--   The Rankin Hecke construction uses the whittaker hecke coset sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftHeckeEigenvalues.lean#L311-L317
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NewformLiftHeckeEigenvalues.lean#L311-L317

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_31.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftHeckeEigenvalues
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinHecke
open Ad3 Ad3.R

theorem GlobalTheory.CompanionTheory.RankinHecke.whittaker_hecke_coset_sum {v : Pl} {φ : G2 → ℂ} {g : G2} {W : GL (Fin 2) (Qv v) → ℂ} (hW : LocFn v φ g W) (ϖ : (Qv v)ˣ)
    {t : ℕ → G2} (ht : ∀ b : ℕ, IsLoc2 v (upm ϖ b) (t b))
    (hinj : Set.InjOn (fun b : ℕ => (b : Qv v)) (Finset.range (pOf v) : Set ℕ)) :
    ∑ b ∈ (Finset.range (pOf v)).image (fun b : ℕ => (b : Qv v)), W (upm ϖ b) =
      ∑ b ∈ Finset.range (pOf v), φ (g * t b) := by sorry
