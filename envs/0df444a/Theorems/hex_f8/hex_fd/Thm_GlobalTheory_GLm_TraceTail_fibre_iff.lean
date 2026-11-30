-- Prove2me | Theorems.hex_f8.hex_fd.Thm_GlobalTheory_GLm_TraceTail_fibre_iff
-- name    : GlobalTheory.GLm.TraceTail.fibre_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T21:54:26.858018+00:00
-- url     : https://prove2.me/theorems/f8fd57e9-be2c-520c-8355-008f557cdca6
-- title:
--   Trace Tail: fibre iff
-- statement:
--   The Trace Tail construction uses the fibre iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsUnitOfIsUniUp.lean#L136-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsUnitOfIsUniUp.lean#L136-L192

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

theorem GlobalTheory.GLm.TraceTail.fibre_iff {N k : ℕ} (hk : k < N) (x : Mt g N) (u : Gn g k) :
    (IsUniUp (u : Mt g k) ∧ InR (k + 1) x ∧ tl (k + 1) x = ((diag1 u (k + 1) : Gn g (k + 1)) : Mt g (k + 1))) ↔
      ((IsUniUp x ∧ ∀ a, a < k → entN x a k = 0) ∧ (u : Mt g k) = tl k x) := by sorry
