-- Prove2me | Theorems.hex_fe.hex_e3.Thm_GlobalTheory_ColNorms_BadPrimes_odd_typePrime_of_two_dvd_cond
-- name    : GlobalTheory.ColNorms.BadPrimes.odd_typePrime_of_two_dvd_cond
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:48:06.558719+00:00
-- url     : https://prove2.me/theorems/fee3b13d-39a6-5789-845b-b2be2e211e48
-- title:
--   Bad Primes: odd type Prime of two dvd cond
-- statement:
--   The Bad Primes construction uses the odd type Prime of two dvd cond property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterSumLocalConstantSecond.lean#L88-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharacterSumLocalConstantSecond.lean#L88-L93

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_00.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IntegralDivUniformizerOfRedZero
import Definitions.hex_a3.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterSumLocalConstantSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder
open GlobalTheory GlobalTheory.ColNorms GlobalTheory.ColNorms.BadPrimes
variable {X : Fields} {Pr : Primes X}

theorem GlobalTheory.ColNorms.BadPrimes.odd_typePrime_of_two_dvd_cond (hX : X.Ok) (hPr : Pr.Ok) (h2 : 2 ∣ Pr.cond) (u : Pr.Word) : Odd (Pr.T u) := by sorry
