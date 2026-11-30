-- Prove2me | Theorems.hex_e5.hex_f2.Thm_GlobalTheory_CompanionTheory_Ar_GR_FundGen_mIdeal_ne_top
-- name    : GlobalTheory.CompanionTheory.Ar.GR.FundGen.mIdeal_ne_top
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:05:17.354825+00:00
-- url     : https://prove2.me/theorems/e5f24d24-e7bc-4ed9-90b7-0acf8aad1e42
-- title:
--   Fund Gen: m Ideal ne top
-- statement:
--   The Fund Gen construction uses the m Ideal ne top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/TeichmullerCharacterOrderGenerates.lean#L53-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/TeichmullerCharacterOrderGenerates.lean#L53-L58

import Mathlib
import Definitions.hex_70.hex_99.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TeichmullerCharacterOrderGenerates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix TensorProduct
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GR GlobalTheory.CompanionTheory.Ar.GR.FundGen

theorem GlobalTheory.CompanionTheory.Ar.GR.FundGen.mIdeal_ne_top {C : Type} [Field C] (v : Valuation C NNReal) (R : Type) [CommRing R]
    [Algebra R C] (hv : v.Integers R) : mIdeal v R hv ≠ ⊤ := by sorry
