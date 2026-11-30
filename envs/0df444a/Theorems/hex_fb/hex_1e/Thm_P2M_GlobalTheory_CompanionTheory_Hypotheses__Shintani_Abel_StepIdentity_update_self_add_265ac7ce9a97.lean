-- Prove2me | Theorems.hex_fb.hex_1e.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_StepIdentity_update_self_add_265ac7ce9a97
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_StepIdentity_update_self_add_265ac7ce9a97
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:07:45.633596+00:00
-- url     : https://prove2.me/theorems/fb1ecb65-f56b-5cb9-ae3f-b9ec2f904dd9
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Step Identity update self add 265ac7ce9a97: P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Step Identity update self add 26
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Step Identity update self add 265ac7ce9a97 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Step Identity update self add 265ac7ce9a97 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AbelSummationByPartsWeights.lean#L23-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/AbelSummationByPartsWeights.lean#L23-L29

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
import Definitions.hex_dd.hex_16.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelSummationByPartsWeights
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel.StepIdentity
variable {r : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_StepIdentity_update_self_add_265ac7ce9a97 (i : Fin r) (m : Fin r → ℕ) (e : ℕ) :
    Function.update m i (m i + e) = m + (Pi.single i e : Fin r → ℕ) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Abel».«StepIdentity».«update_self_add» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_StepIdentity_update_self_add_265ac7ce9a97
