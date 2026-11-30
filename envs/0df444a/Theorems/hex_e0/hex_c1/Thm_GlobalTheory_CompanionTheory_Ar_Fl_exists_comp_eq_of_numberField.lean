-- Prove2me | Theorems.hex_e0.hex_c1.Thm_GlobalTheory_CompanionTheory_Ar_Fl_exists_comp_eq_of_numberField
-- name    : GlobalTheory.CompanionTheory.Ar.Fl.exists_comp_eq_of_numberField
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:43:27.953848+00:00
-- url     : https://prove2.me/theorems/e0c185e0-2638-4b65-a9de-389599bd5562
-- title:
--   Fl: exists comp eq of number Field
-- statement:
--   The Fl construction uses the exists comp eq of number Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/ExistsExtensionEmbeddingAlgClosed.lean#L7-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/ExistsExtensionEmbeddingAlgClosed.lean#L7-L19

import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_a4.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_ExistsExtensionEmbeddingAlgClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl

theorem GlobalTheory.CompanionTheory.Ar.Fl.exists_comp_eq_of_numberField (k k' A : Type) [Field k] [NumberField k] [Field k']
    [NumberField k'] [Field A] [CharZero A] [IsAlgClosed A] (f : k →+* k') (j : k →+* A) :
    ∃ j' : k' →+* A, j'.comp f = j := by sorry
