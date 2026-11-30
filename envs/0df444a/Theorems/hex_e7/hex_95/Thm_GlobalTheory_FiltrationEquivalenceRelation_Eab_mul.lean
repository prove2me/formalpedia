-- Prove2me | Theorems.hex_e7.hex_95.Thm_GlobalTheory_FiltrationEquivalenceRelation_Eab_mul
-- name    : GlobalTheory.FiltrationEquivalenceRelation.Eab_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:13:13.06213+00:00
-- url     : https://prove2.me/theorems/e795c064-4e38-58c2-a300-495e10408575
-- title:
--   Filtration Equivalence Relation: Eab mul
-- statement:
--   The Filtration Equivalence Relation construction uses the Eab mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L1167-L1170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemOrthSucc.lean#L1167-L1170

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

theorem GlobalTheory.FiltrationEquivalenceRelation.Eab_mul (a b c d : Ix p q) : Eab a b * Eab c d = if b = c then Eab a d else 0 := by sorry
