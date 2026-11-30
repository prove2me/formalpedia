-- Prove2me | Theorems.hex_fb.hex_60.Thm_GlobalTheory_PrimeElement_algebraMap_away_injective
-- name    : GlobalTheory.PrimeElement.algebraMap_away_injective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T18:53:37.188202+00:00
-- url     : https://prove2.me/theorems/fb600553-fccc-46e6-9178-358c8a51864e
-- title:
--   Prime Element: algebra Map away injective
-- statement:
--   The Prime Element construction uses the algebra Map away injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsUnitAlgebraMapEqOfValuationEqOne.lean#L102-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsUnitAlgebraMapEqOfValuationEqOne.lean#L102-L110

import Mathlib
import Definitions.hex_12.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitAlgebraMapEqOfValuationEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory GlobalTheory.PrimeElement
variable {R : Type*} [CommRing R] {π : R}
variable [(Ideal.span {π}).IsPrime]
  (A : Type*) [CommRing A] [Algebra R A] [IsLocalization.Away π A]
  (S : Type*) [CommRing S] [Algebra R S] [IsLocalization.AtPrime S (Ideal.span {π})]
  (K : Type*) [CommRing K] [IsDomain K] [Algebra R K] [FaithfulSMul R K]
  [Algebra A K] [IsScalarTower R A K] [Algebra S K] [IsScalarTower R S K]
omit [(Ideal.span {π}).IsPrime]

theorem GlobalTheory.PrimeElement.algebraMap_away_injective (hπ : π ≠ 0) : Function.Injective (algebraMap A K) := by sorry
