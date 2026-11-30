-- Prove2me | Theorems.hex_f2.hex_17.Thm_GlobalTheory_GLm_TraceTail_isUniUp_iff
-- name    : GlobalTheory.GLm.TraceTail.isUniUp_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T03:46:32.402727+00:00
-- url     : https://prove2.me/theorems/f217853c-607b-4161-9ef8-51357220934a
-- title:
--   Trace Tail: is Uni Up iff
-- statement:
--   The Trace Tail construction uses the is Uni Up iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsUnitOfIsUniUp.lean#L112-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsUnitOfIsUniUp.lean#L112-L121

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_63.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsUnitOfIsUniUp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.TraceTail
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GLm.TraceTail.isUniUp_iff {n : ℕ} (M : Mt g n) : IsUniUp M ↔
    ∀ a b, a < n → b < n → (b < a → entN M a b = 0) ∧ (a = b → entN M a b = 1) := by sorry
