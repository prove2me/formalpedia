-- Prove2me | Theorems.hex_fe.hex_05.Thm_GlobalTheory_CompanionTheory_Ar_Fl_ValRing_unitBall_eq
-- name    : GlobalTheory.CompanionTheory.Ar.Fl.ValRing.unitBall_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:35:27.291907+00:00
-- url     : https://prove2.me/theorems/fe0572e1-4e6b-414f-b31a-8bc62bc41007
-- title:
--   Val Ring: unit Ball eq
-- statement:
--   The Val Ring construction uses the unit Ball eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/PadicEmbeddingDiscreteValuationRing.lean#L120-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/PadicEmbeddingDiscreteValuationRing.lean#L120-L135

import Mathlib
import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_38.hex_97.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_PadicEmbeddingDiscreteValuationRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Fl.ValRing
open NumberField IsDedekindDomain
variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes} (j : K →+* ℂ_[p])

theorem GlobalTheory.CompanionTheory.Ar.Fl.ValRing.unitBall_eq : unitBall j = ((place j).valuation K).valuationSubring := by sorry
