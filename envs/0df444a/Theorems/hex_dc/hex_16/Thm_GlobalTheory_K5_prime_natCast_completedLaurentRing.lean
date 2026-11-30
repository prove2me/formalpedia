-- Prove2me | Theorems.hex_dc.hex_16.Thm_GlobalTheory_K5_prime_natCast_completedLaurentRing
-- name    : GlobalTheory.K5.prime_natCast_completedLaurentRing
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:45:09.50408+00:00
-- url     : https://prove2.me/theorems/dc164ab8-e422-47f6-a146-64d477e2fe29
-- title:
--   K5: prime nat Cast completed Laurent Ring
-- statement:
--   The K5 construction uses the prime nat Cast completed Laurent Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrimeNatCastCompletedLaurentRingOfPrime.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrimeNatCastCompletedLaurentRingOfPrime.lean#L15-L23

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_a7.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdicCompletionValuationRingCompleteValuationDoma
import Definitions.hex_81.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimeNatCastCompletedLaurentRingOfPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.K5
variable (p : ℕ) [Fact p.Prime]

theorem GlobalTheory.K5.prime_natCast_completedLaurentRing : Prime (p : O0 p) := by sorry
