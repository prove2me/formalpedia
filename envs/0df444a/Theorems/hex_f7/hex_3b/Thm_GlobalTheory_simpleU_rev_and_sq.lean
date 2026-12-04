-- Prove2me | Theorems.hex_f7.hex_3b.Thm_GlobalTheory_simpleU_rev_and_sq
-- name    : GlobalTheory.simpleU_rev_and_sq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:53:45.924555+00:00
-- url     : https://prove2.me/theorems/f73b6d89-a3ff-51dc-809f-7e89ae2deec0
-- title:
--   Global Theory: simple U rev and sq
-- statement:
--   The Global Theory construction uses the simple U rev and sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryWeylSimpleReflectionRevCommSqEqOne.lean#L7-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryWeylSimpleReflectionRevCommSqEqOne.lean#L7-L26

import Mathlib
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_38.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryWeylSimpleReflectionRevCommSqEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG
open GlobalTheory

theorem GlobalTheory.simpleU_rev_and_sq : ∀ (n : ℕ) (k : Fin (n / 2)), (∀ i, simpleU k i.rev = (simpleU k i).rev) ∧ simpleU k * simpleU k = 1 := by sorry
