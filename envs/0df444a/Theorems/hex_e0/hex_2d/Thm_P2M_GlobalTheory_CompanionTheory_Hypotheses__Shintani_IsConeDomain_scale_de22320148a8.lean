-- Prove2me | Theorems.hex_e0.hex_2d.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_IsConeDomain_scale_de22320148a8
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_IsConeDomain_scale_de22320148a8
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:10:46.750893+00:00
-- url     : https://prove2.me/theorems/e02da1dd-c71f-5cf5-8149-480d6e7ac47d
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Is Cone Domain scale de22320148a8: P2 M Global Theory Companion Theory Hypotheses  Shintani Is Cone Domain scale de22320148a8
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Is Cone Domain scale de22320148a8 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Is Cone Domain scale de22320148a8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RayClassConeParametrization.lean#L176-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RayClassConeParametrization.lean#L176-L187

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_IsConeDomain_scale_de22320148a8 {𝔣 : Ideal (𝓞 F)} {ι : Type} {r : ι → ℕ} {v : ∀ c, Fin (r c) → F} (h : IsConeDomain 𝔣 r v) {N : ℕ} (hN : 0 < N)
    {u : ∀ c, Fin (r c) → F} (hu : ∀ c i, u c i = (N : F) * v c i) : IsConeDomain 𝔣 r u := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«IsConeDomain».«scale» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_IsConeDomain_scale_de22320148a8
