-- Prove2me | Theorems.hex_e3.hex_84.Thm_GlobalTheory_FiltrationEquivalenceRelation_sumK
-- name    : GlobalTheory.FiltrationEquivalenceRelation.sumK
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:15:12.72212+00:00
-- url     : https://prove2.me/theorems/e3842c0f-e5b3-5086-867c-11337034e2e2
-- title:
--   Filtration Equivalence Relation: sum K
-- statement:
--   The Filtration Equivalence Relation construction uses the sum K property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L447-L452
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L447-L452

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
variable {E : Ix p q → Ix p q → Module.End ℂ V}

theorem GlobalTheory.FiltrationEquivalenceRelation.sumK (h : Rep E) {v : V} {c : ℝ} (hv : CK E v = (c : ℂ) • v) :
    ∑ a, ∑ b, ‖Kc E a b v‖ ^ 2 = c * ‖v‖ ^ 2 := by sorry
