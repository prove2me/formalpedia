-- Prove2me | Theorems.hex_e4.hex_0e.Thm_GlobalTheory_FiltrationEquivalenceRelation_NN_mem
-- name    : GlobalTheory.FiltrationEquivalenceRelation.NN_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:13:14.858137+00:00
-- url     : https://prove2.me/theorems/e40e051c-7d18-52c7-90d3-afe04779bb78
-- title:
--   Filtration Equivalence Relation: NN mem
-- statement:
--   The Filtration Equivalence Relation construction uses the NN mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L553-L567
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L553-L567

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

theorem GlobalTheory.FiltrationEquivalenceRelation.NN_mem (h : Rep E) {S : Submodule ℂ V} (hS : KSt E S) (a b c d : Ix p q) {x : V} (hx : x ∈ S) :
    Nc E a b (Nc E c d x) - Nc E c d (Nc E a b x) ∈ S := by sorry
