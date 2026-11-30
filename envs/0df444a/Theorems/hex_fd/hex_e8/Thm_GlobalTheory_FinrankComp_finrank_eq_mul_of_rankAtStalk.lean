-- Prove2me | Theorems.hex_fd.hex_e8.Thm_GlobalTheory_FinrankComp_finrank_eq_mul_of_rankAtStalk
-- name    : GlobalTheory.FinrankComp.finrank_eq_mul_of_rankAtStalk
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:57:43.138274+00:00
-- url     : https://prove2.me/theorems/fde8f4e5-890c-59e9-b78f-e4cb179f034c
-- title:
--   Finrank Comp: finrank eq mul of rank At Stalk
-- statement:
--   The Finrank Comp construction uses the finrank eq mul of rank At Stalk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankEqMulOfRankAtStalk.lean#L6-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankEqMulOfRankAtStalk.lean#L6-L20

import Mathlib
import Definitions.hex_5f.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankEqMulOfRankAtStalk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open GlobalTheory GlobalTheory.FinrankComp

theorem GlobalTheory.FinrankComp.finrank_eq_mul_of_rankAtStalk (K S T : Type*) [Field K] [CommRing S] [AddCommGroup T]
    [Algebra K S] [Module S T] [Module K T] [IsScalarTower K S T] [Module.Finite K S]
    [Module.Finite S T] [Module.Flat S T] (d : ℕ)
    (h : ∀ p : PrimeSpectrum S, Module.rankAtStalk T p = d) :
    Module.finrank K T = d * Module.finrank K S := by sorry
