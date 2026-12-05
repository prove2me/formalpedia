-- Prove2me | Theorems.hex_dc.hex_7b.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_exists_avoid_one_acaa54f319e5
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_exists_avoid_one_acaa54f319e5
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:48:53.170664+00:00
-- url     : https://prove2.me/theorems/dc7bfddf-fb50-5eb2-b298-f4f229e90875
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani exists avoid one acaa54f319e5: P2 M Global Theory Companion Theory Hypotheses  Shintani exists avoid one acaa54f319e5
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani exists avoid one acaa54f319e5 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani exists avoid one acaa54f319e5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsAvoidOne.lean#L26-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ExistsAvoidOne.lean#L26-L52

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_95.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_RayClassGroupFiniteRepresentativesStatement
import Definitions.hex_a6.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsShintaniConeDomainStatement
import Definitions.hex_33.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_RayClassConeParametrizationStatement
import Definitions.hex_c8.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuationBis
import Definitions.hex_2a.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialZetaTwistedEntireDifferenceStatement
import Definitions.hex_2c.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialZetaRayClassSummableStatement
import Definitions.hex_6e.hex_33.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsPrimeDegreeOneAvoidingStatement
import Definitions.hex_4b.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialZetaMeromorphicFromTwistsStatement
import Definitions.hex_61.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_RayClassPrimeMultiplicationPermutationStatement
import Definitions.hex_7c.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialZetaPrimeTwistSummableStatement
import Definitions.hex_31.hex_15.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsAvoidOne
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
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
variable (F : Type) [Field F] [NumberField F] [IsTotallyReal F]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_exists_avoid_one_acaa54f319e5 (𝔣 𝔞 : Ideal (𝓞 F)) (h𝔣 : 𝔣 ≠ ⊥) (h𝔞 : CoprimeTo F 𝔣 𝔞) (ι : Type) [Fintype ι] (r : ι → ℕ)
    (v : ∀ c, Fin (r c) → F) (hv : IsConeDomain 𝔣 r v) :
    ∃ W : Finset (𝓞 F), (∀ x ∈ W, x ≠ 0) ∧
      (∀ s : ℂ, 1 < s.re → Summable (fun I : {I : Ideal (𝓞 F) // CoprimeTo F 𝔣 I ∧ RayRel F 𝔣 I 𝔞} =>
        ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s))) ∧
      ∀ 𝔠 : Ideal (𝓞 F), 𝔠.IsPrime → (Ideal.absNorm 𝔠).Prime → (∀ x ∈ W, x ∉ 𝔠) →
        ∃ T : ℂ → ℂ, Differentiable ℂ T ∧
          (∀ s : ℂ, 1 < s.re → HasSum (fun I : {I : Ideal (𝓞 F) // CoprimeTo F 𝔣 I ∧ RayRel F 𝔣 I 𝔞} =>
            (classWeight (Ideal.absNorm 𝔠) 𝔠 I.1 : ℂ) * ((Ideal.absNorm I.1 : ℕ) : ℂ) ^ (-s)) (T s)) ∧
          ∀ k : ℕ, 1 ≤ k → ∃ q : ℚ, T (1 - (k : ℂ)) = (q : ℂ) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«exists_avoid_one» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_exists_avoid_one_acaa54f319e5
