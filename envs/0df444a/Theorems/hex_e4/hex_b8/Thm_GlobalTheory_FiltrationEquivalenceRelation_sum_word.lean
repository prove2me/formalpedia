-- Prove2me | Theorems.hex_e4.hex_b8.Thm_GlobalTheory_FiltrationEquivalenceRelation_sum_word
-- name    : GlobalTheory.FiltrationEquivalenceRelation.sum_word
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T10:02:23.551166+00:00
-- url     : https://prove2.me/theorems/e4b83b1f-2268-5bf3-85ef-173b9dbefcf3
-- title:
--   Filtration Equivalence Relation: sum word
-- statement:
--   The Filtration Equivalence Relation construction uses the sum word property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L580-L583
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L580-L583

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_7f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOrthSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FiltrationEquivalenceRelation
open Formalism.BasicNotions.TH
open scoped InnerProductSpace
variable {p q : ℕ}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {E : Ix p q → Ix p q → Module.End ℂ V} {U : Submodule ℂ V} {π : Module.End ℂ V}

theorem GlobalTheory.FiltrationEquivalenceRelation.sum_word {M : Type} [AddCommMonoid M] {k : ℕ} (f : (Fin (k + 1) → Ix p q × Ix p q) → M) :
    ∑ w, f w = ∑ c, ∑ d, ∑ w : Fin k → Ix p q × Ix p q, f (Fin.cons (c, d) w) := by sorry
