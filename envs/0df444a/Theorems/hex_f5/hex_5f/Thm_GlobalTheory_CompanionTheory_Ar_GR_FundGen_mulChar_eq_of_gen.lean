-- Prove2me | Theorems.hex_f5.hex_5f.Thm_GlobalTheory_CompanionTheory_Ar_GR_FundGen_mulChar_eq_of_gen
-- name    : GlobalTheory.CompanionTheory.Ar.GR.FundGen.mulChar_eq_of_gen
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:56:15.901469+00:00
-- url     : https://prove2.me/theorems/f55f27cb-7586-430b-9c45-6a902d23c452
-- title:
--   Fund Gen: mul Char eq of gen
-- statement:
--   The Fund Gen construction uses the mul Char eq of gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/TeichmullerCharacterOrderGenerates.lean#L88-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/TeichmullerCharacterOrderGenerates.lean#L88-L94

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

theorem GlobalTheory.CompanionTheory.Ar.GR.FundGen.mulChar_eq_of_gen {F R : Type} [Field F] [CommRing R] (g : Fˣ)
    (hg : ∀ y : Fˣ, y ∈ Submonoid.powers g) (χ χ' : MulChar F R)
    (h : χ (g : F) = χ' (g : F)) : χ = χ' := by sorry
