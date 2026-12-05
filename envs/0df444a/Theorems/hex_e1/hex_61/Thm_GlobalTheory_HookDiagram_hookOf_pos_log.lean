-- Prove2me | Theorems.hex_e1.hex_61.Thm_GlobalTheory_HookDiagram_hookOf_pos_log
-- name    : GlobalTheory.HookDiagram.hookOf_pos_log
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:52:47.281418+00:00
-- url     : https://prove2.me/theorems/e161744c-5430-5d08-8445-8cd8ffdda5c2
-- title:
--   Hook Diagram: hook Of pos log
-- statement:
--   The Hook Diagram construction uses the hook Of pos log property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HookProductPosLogEq.lean#L65-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HookProductPosLogEq.lean#L65-L123

import Mathlib
import Definitions.hex_e7.hex_d8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TwistedLevelValues
import Definitions.hex_4e.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HookREqHookProd
import Definitions.hex_aa.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookProductPosLogEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HookDiagram

theorem GlobalTheory.HookDiagram.hookOf_pos_log (n : ℕ) (a : ℕ → ℕ) (ha : ∀ x y, x ≤ y → y < n → a y ≤ a x) :
    0 < GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues.hookOf n a ∧
      Real.log (GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues.hookOf n a : ℝ) = Formalism.BasicNotions.DV.logHook n (fun k => (a k : ℝ)) := by sorry
