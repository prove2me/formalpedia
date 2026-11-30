-- Prove2me | Theorems.hex_f1.hex_d2.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_exists_classParam_9249d1a0a50f
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_exists_classParam_9249d1a0a50f
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:08:53.985911+00:00
-- url     : https://prove2.me/theorems/f1d2f9ef-7a1d-566f-98b6-5512b9319d37
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani exists class Param 9249d1a0a50f: P2 M Global Theory Companion Theory Hypotheses  Shintani exists class Param 9249d1a0a50f
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani exists class Param 9249d1a0a50f construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani exists class Param 9249d1a0a50f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RayClassConeParametrization.lean#L345-L357
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RayClassConeParametrization.lean#L345-L357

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_exists_classParam_9249d1a0a50f : ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (𝔣 : Ideal (𝓞 F)), 𝔣 ≠ ⊥ →
    ∀ (ι : Type) [Fintype ι] (r : ι → ℕ) (v : ∀ c, Fin (r c) → F), IsConeDomain 𝔣 r v →
      ∀ 𝔞 : Ideal (𝓞 F), CoprimeTo F 𝔣 𝔞 →
        ∃ (𝔟 : Ideal (𝓞 F)) (J : Type) (_ : Fintype J) (r' : J → ℕ) (y : J → 𝓞 F) (v' : ∀ j, Fin (r' j) → 𝓞 F),
          ClassParam 𝔣 𝔞 𝔟 r' y v' := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«exists_classParam» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_exists_classParam_9249d1a0a50f
