-- Prove2me | Theorems.hex_e4.hex_b4.Thm_GlobalTheory_UseLoc_exists_intRetraction
-- name    : GlobalTheory.UseLoc.exists_intRetraction
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:21:11.703369+00:00
-- url     : https://prove2.me/theorems/e4b440fa-e15f-507f-8f57-6016938b624d
-- title:
--   Use Loc: exists int Retraction
-- statement:
--   The Use Loc construction uses the exists int Retraction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIntegralRetractionLocalIntegers.lean#L80-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIntegralRetractionLocalIntegers.lean#L80-L94

import Mathlib
import Definitions.hex_ab.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftQMk
import Definitions.hex_95.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralRetractionLocalIntegers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.N Formalism.BasicNotions.Loc GlobalTheory.UseLoc
open GlobalTheory GlobalTheory.UseLoc
set_option synthInstance.maxHeartbeats 400000

theorem GlobalTheory.UseLoc.exists_intRetraction : ∀ {l : ℕ} [Fact l.Prime] {LL LL' : FinExt l} (h : LL.1 ≤ LL'.1),
    ∃ r : ↥(OL LL') →+ ↥(OL LL), (∀ (a : ↥(OL LL)) (x : ↥(OL LL')), r (incO h a * x) = a * r x) ∧ r 1 = 1 := by sorry
