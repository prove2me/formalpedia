-- Prove2me | Theorems.hex_fe.hex_e7.Thm_GlobalTheory_WildChar_sub_lt_of_wild
-- name    : GlobalTheory.WildChar.sub_lt_of_wild
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T04:12:40.965641+00:00
-- url     : https://prove2.me/theorems/fee7f400-3b09-48a3-b58b-86967afdb7ff
-- title:
--   Wild Char: sub lt of wild
-- statement:
--   The Wild Char construction uses the sub lt of wild property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CharacterTrivialAtWildOfCoprimePow.lean#L30-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/CharacterTrivialAtWildOfCoprimePow.lean#L30-L42

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_bb.hex_45.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharacterTrivialAtWildOfCoprimePow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
noncomputable section
open GlobalTheory GlobalTheory.WildChar

theorem GlobalTheory.WildChar.sub_lt_of_wild {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] (A : ValuationSubring Ω)
    (τ : Gal(Ω/F)) (hτ : ∀ y : Ω, y ≠ 0 → A.valuation (τ y / y - 1) < 1) (y : Ω) (hy : y ≠ 0) :
    A.valuation (τ y - y) < A.valuation y := by sorry
