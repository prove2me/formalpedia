-- Prove2me | Theorems.hex_e5.hex_49.Thm_GlobalTheory_T_preconnected_fibre_adjacent_components
-- name    : GlobalTheory.T.preconnected_fibre_adjacent_components
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:11:31.04884+00:00
-- url     : https://prove2.me/theorems/e549208f-ffe5-4c43-bc5c-24c0418d4f58
-- title:
--   T: preconnected fibre adjacent components
-- statement:
--   The T construction uses the preconnected fibre adjacent components property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PreconnectedFibreAdjacentComponentsStatement.lean#L6-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PreconnectedFibreAdjacentComponentsStatement.lean#L6-L10

import Mathlib
import Definitions.hex_50.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreconnectedFibreAdjacentComponents
import Mathlib
import Definitions.hex_9f.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreconnectedFibreAdjacentComponentsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.preconnected_fibre_adjacent_components : ∀ (T : Type) [TopologicalSpace T] (S : Set T) (W : Finset T) (e : T → ℚ), _root_.IsPreconnected S →
    (∀ w ∈ W, closure {w} ⊆ S) → (∀ x ∈ S, ∃ w ∈ W, x ∈ closure {w}) → (∀ w ∈ W, 0 ≤ e w) →
    (∃ w ∈ W, e w = 0) → (∃ w ∈ W, 0 < e w) →
      ∃ i ∈ W, ∃ k ∈ W, e i = 0 ∧ 0 < e k ∧ (closure {i} ∩ closure {k}).Nonempty := by sorry
