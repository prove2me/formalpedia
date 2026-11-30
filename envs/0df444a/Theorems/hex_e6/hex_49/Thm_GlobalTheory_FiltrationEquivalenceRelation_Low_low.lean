-- Prove2me | Theorems.hex_e6.hex_49.Thm_GlobalTheory_FiltrationEquivalenceRelation_Low_low
-- name    : GlobalTheory.FiltrationEquivalenceRelation.Low_low
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:13:14.279463+00:00
-- url     : https://prove2.me/theorems/e649226d-9222-5b88-a6c3-910b8c4b2dc3
-- title:
--   Filtration Equivalence Relation: Low low
-- statement:
--   The Filtration Equivalence Relation construction uses the Low low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L943-L945
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L943-L945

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

theorem GlobalTheory.FiltrationEquivalenceRelation.Low_low (u : V) {a b : Ix p q} (hab : posC a b) {x : V} (hx : x ∈ Low E u) :
    E b a x ∈ Low E u := by sorry
