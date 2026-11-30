-- Prove2me | Theorems.hex_fe.hex_8a.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_exists_complement_bbd645fd69a1
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_exists_complement_bbd645fd69a1
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:19:19.427067+00:00
-- url     : https://prove2.me/theorems/fe8ae689-0042-47e3-bfe2-66527457890a
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani exists complement bbd645fd69a1: P2 M Global Theory Companion Theory Hypotheses  Shintani exists complement bbd645fd69a1
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani exists complement bbd645fd69a1 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani exists complement bbd645fd69a1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RayClassConeParametrization.lean#L24-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RayClassConeParametrization.lean#L24-L67

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_3a.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_RayClassConeParametrization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
variable {F : Type} [Field F] [NumberField F]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_exists_complement_bbd645fd69a1 {𝔣 𝔞 : Ideal (𝓞 F)} (h𝔣 : 𝔣 ≠ ⊥) (h𝔞 : CoprimeTo F 𝔣 𝔞) :
    ∃ (𝔟 : Ideal (𝓞 F)) (x₀ : 𝓞 F), CoprimeTo F 𝔣 𝔟 ∧ x₀ ≠ 0 ∧ x₀ - 1 ∈ 𝔣 ∧ TotPos F (x₀ : F) ∧
      𝔞 * 𝔟 = Ideal.span {x₀} := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«exists_complement» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_exists_complement_bbd645fd69a1
