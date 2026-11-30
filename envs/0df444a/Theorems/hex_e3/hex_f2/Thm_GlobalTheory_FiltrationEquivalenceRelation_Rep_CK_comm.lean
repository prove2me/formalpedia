-- Prove2me | Theorems.hex_e3.hex_f2.Thm_GlobalTheory_FiltrationEquivalenceRelation_Rep_CK_comm
-- name    : GlobalTheory.FiltrationEquivalenceRelation.Rep.CK_comm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:35:30.018085+00:00
-- url     : https://prove2.me/theorems/e3f2c707-0ec6-5a3b-a1bd-36c1acad4ac9
-- title:
--   Rep: CK comm
-- statement:
--   The Rep construction uses the CK comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L303-L329
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L303-L329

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

theorem GlobalTheory.FiltrationEquivalenceRelation.Rep.CK_comm (h : Rep E) {c d : Ix p q} (hcd : sameBlock c d) (x : V) :
    E c d (CK E x) = CK E (E c d x) := by sorry
