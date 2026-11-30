-- Prove2me | Theorems.hex_fd.hex_2d.Thm_GlobalTheory_CompanionTheory_AdelicHeis_pure_mem
-- name    : GlobalTheory.CompanionTheory.AdelicHeis.pure_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:32:54.586562+00:00
-- url     : https://prove2.me/theorems/fd2d70b4-7f88-5f00-a745-a01f086b81e6
-- title:
--   Adelic Heis: pure mem
-- statement:
--   The Adelic Heis construction uses the pure mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/ThetaDistributionNonzeroAdmissible.lean#L112-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/ThetaDistributionNonzeroAdmissible.lean#L112-L150

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_34.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionNonzeroAdmissible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.WeilM MeasureTheory
open scoped TensorProduct Topology Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdelicHeis
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.CompanionTheory.AdelicHeis.pure_mem {κ : Type} [Fintype κ] (ψ : AddChar (AdeleRing (𝓞 F) F) ℂ) (hψ : Continuous ψ) (hn : ∀ x, ‖ψ x‖ = 1)
    (x₁ y : κ → AdeleRing (𝓞 F) F) (f : SchwartzMap (κ → mixedEmbedding.mixedSpace F) ℂ)
    (g : (κ → FiniteAdeleRing (𝓞 F) F) → ℂ) (hg : g ∈ SB (κ → FiniteAdeleRing (𝓞 F) F)) :
    (fun x => ψ (x ⬝ᵥ y) * pureA F f g (x + x₁)) ∈ schA F κ := by sorry
