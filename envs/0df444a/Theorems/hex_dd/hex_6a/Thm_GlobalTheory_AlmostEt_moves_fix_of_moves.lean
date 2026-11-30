-- Prove2me | Theorems.hex_dd.hex_6a.Thm_GlobalTheory_AlmostEt_moves_fix_of_moves
-- name    : GlobalTheory.AlmostEt.moves_fix_of_moves
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:12:34.17489+00:00
-- url     : https://prove2.me/theorems/dd6affa7-5d79-5e39-913e-98396449580f
-- title:
--   Almost Et: moves fix of moves
-- statement:
--   The Almost Et construction uses the moves fix of moves property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MovesIntegersAlmostUnitDistanceFixedSubfield.lean#L9-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MovesIntegersAlmostUnitDistanceFixedSubfield.lean#L9-L71

import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_0a.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MovesIntegersAlmostUnitDistanceFixedSubfield
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt
open scoped NNReal
open GlobalTheory GlobalTheory.AlmostEt
open Polynomial

theorem GlobalTheory.AlmostEt.moves_fix_of_moves : ∀ (L : Type) [Field L] (v : Valuation L ℝ≥0) (G : Type) [Group G]
    [MulSemiringAction G L] [Finite G], (∀ (g : G) (x : L), v (g • x) = v x) →
    ∀ (N : Subgroup G) (i : ℝ≥0), i < 1 → (∀ τ ∈ N, ∀ x : L, v x ≤ 1 → v (τ • x - x) ≤ i) →
    ∀ σ : G, Moves v ⊤ σ → Moves v (Fix L N) σ := by sorry
