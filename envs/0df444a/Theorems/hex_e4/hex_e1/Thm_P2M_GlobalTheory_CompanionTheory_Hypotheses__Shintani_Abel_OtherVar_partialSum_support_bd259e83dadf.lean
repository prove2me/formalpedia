-- Prove2me | Theorems.hex_e4.hex_e1.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_OtherVar_partialSum_support_bd259e83dadf
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_OtherVar_partialSum_support_bd259e83dadf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:10:19.55711+00:00
-- url     : https://prove2.me/theorems/e4e126dd-8bb4-5c4d-a04e-2474f9ac77f1
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Other Var partial Sum support bd259e83dadf: P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Other Var partial Sum support bd
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Other Var partial Sum support bd259e83dadf construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Other Var partial Sum support bd259e83dadf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SummationOperatorsPreserveOtherIndex.lean#L101-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SummationOperatorsPreserveOtherIndex.lean#L101-L105

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
import Definitions.hex_6e.hex_80.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SummationOperatorsPreserveOtherIndex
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
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel.OtherVar
variable {r : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_OtherVar_partialSum_support_bd259e83dadf {i k : Fin r} (h : k ≠ i) {v : (Fin r → ℕ) → ℚ}
    (hs : ∀ m, m k ≠ 0 → v m = 0) (m : Fin r → ℕ) (hm : m k ≠ 0) : partialSum i v m = 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Abel».«OtherVar».«partialSum_support» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_OtherVar_partialSum_support_bd259e83dadf
