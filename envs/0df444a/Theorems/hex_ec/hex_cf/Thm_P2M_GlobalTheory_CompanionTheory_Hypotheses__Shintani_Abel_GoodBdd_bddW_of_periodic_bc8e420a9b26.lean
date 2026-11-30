-- Prove2me | Theorems.hex_ec.hex_cf.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_GoodBdd_bddW_of_periodic_bc8e420a9b26
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_GoodBdd_bddW_of_periodic_bc8e420a9b26
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:19:57.141056+00:00
-- url     : https://prove2.me/theorems/eccfe901-eab0-5b0e-b2dc-9d583bb3579e
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Good Bdd bdd W of periodic bc8e420a9b26: P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Good Bdd bdd W of periodic bc8e420a
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Good Bdd bdd W of periodic bc8e420a9b26 construction uses the P2 M Global Theory Companion Theory Hypotheses  Shintani Abel Good Bdd bdd W of periodic bc8e420a9b26 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PeriodicWeightBounded.lean#L33-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/PeriodicWeightBounded.lean#L33-L41

import Mathlib
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_f8.hex_24.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialSum
import Definitions.hex_5e.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PeriodicWeightBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.MainNotions.ShortIntervalPrimes GlobalTheory.RayZeta GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Abel.GoodBdd

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_GoodBdd_bddW_of_periodic_bc8e420a9b26 : ∀ (r l : ℕ) (v : (Fin r → ℕ) → ℚ), 0 < l →
    (∀ i, ∀ m, v (m + (Pi.single i l : Fin r → ℕ)) = v m) → BddW v := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Shintani».«Abel».«GoodBdd».«bddW_of_periodic» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Shintani_Abel_GoodBdd_bddW_of_periodic_bc8e420a9b26
