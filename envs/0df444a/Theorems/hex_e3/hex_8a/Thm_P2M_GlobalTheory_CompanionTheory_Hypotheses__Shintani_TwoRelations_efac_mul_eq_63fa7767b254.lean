-- Prove2me | Theorems.hex_e3.hex_8a.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_TwoRelations_efac_mul_eq_63fa7767b254
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_TwoRelations_efac_mul_eq_63fa7767b254
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:08:59.651599+00:00
-- url     : https://prove2.me/theorems/e38aa13e-6512-5611-a5a3-43fe51ab7e3d
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Two Relations efac mul eq 63fa7767b254: P2 M Global Theory Companion Theory Hypotheses  Shintani Two Relations efac mul eq 63fa7767b254
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Two Relations efac mul eq 63fa7767b254 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Two Relations efac mul eq 63fa7767b254 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PartialZetaMeromorphicFromTwists.lean#L65-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PartialZetaMeromorphicFromTwists.lean#L65-L70

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialZetaMeromorphicFromTwists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.TwoRelations
open Filter Topology

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_TwoRelations_efac_mul_eq_63fa7767b254 {G : Type} [Fintype G] {D T : G → ℂ → ℂ} {l : ℕ} {τ : Equiv.Perm G} {s : ℂ}
    (hrel : ∀ c, mult l s * D (τ c) s - D c s = T c s) (c : G) :
    efac l (orderOf τ) s * D c s = wsum T l τ (orderOf τ) c s := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«TwoRelations».«efac_mul_eq» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_TwoRelations_efac_mul_eq_63fa7767b254
