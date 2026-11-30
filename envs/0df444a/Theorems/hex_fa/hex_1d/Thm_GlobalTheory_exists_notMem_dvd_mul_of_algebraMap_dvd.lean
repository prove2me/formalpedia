-- Prove2me | Theorems.hex_fa.hex_1d.Thm_GlobalTheory_exists_notMem_dvd_mul_of_algebraMap_dvd
-- name    : GlobalTheory.exists_notMem_dvd_mul_of_algebraMap_dvd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:25:51.882315+00:00
-- url     : https://prove2.me/theorems/fa1d7f19-16c8-59be-9ab3-ed714463b725
-- title:
--   Global Theory: exists not Mem dvd mul of algebra Map dvd
-- statement:
--   The Global Theory construction uses the exists not Mem dvd mul of algebra Map dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocallyAssociatedAtHeightOnePrime.lean#L7-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocallyAssociatedAtHeightOnePrime.lean#L7-L18

import Mathlib
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_ac.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocallyAssociatedAtHeightOnePrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory

theorem GlobalTheory.exists_notMem_dvd_mul_of_algebraMap_dvd {B : Type} [CommRing B] (Q : Ideal B) [Q.IsPrime]
    {a b : B}
    (h : algebraMap B (Localization.AtPrime Q) a ∣ algebraMap B (Localization.AtPrime Q) b) :
    ∃ t ∉ Q, a ∣ t * b := by sorry
