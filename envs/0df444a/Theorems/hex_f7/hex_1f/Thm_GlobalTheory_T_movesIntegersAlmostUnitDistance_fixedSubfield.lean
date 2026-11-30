-- Prove2me | Theorems.hex_f7.hex_1f.Thm_GlobalTheory_T_movesIntegersAlmostUnitDistance_fixedSubfield
-- name    : GlobalTheory.T.movesIntegersAlmostUnitDistance_fixedSubfield
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:26:31.802287+00:00
-- url     : https://prove2.me/theorems/f71f5e48-dfb3-5212-9b4a-0b5555c9669c
-- title:
--   T: moves Integers Almost Unit Distance fixed Subfield
-- statement:
--   The T construction uses the moves Integers Almost Unit Distance fixed Subfield property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MovesIntegersAlmostUnitDistanceFixedSubfieldStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MovesIntegersAlmostUnitDistanceFixedSubfieldStatement.lean#L7-L8

import Mathlib
import Definitions.hex_0a.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MovesIntegersAlmostUnitDistanceFixedSubfield
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_3d.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MovesIntegersAlmostUnitDistanceFixedSubfieldStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.movesIntegersAlmostUnitDistance_fixedSubfield : ∀ (L : Type) [Field L] (v : Valuation L ℝ≥0) (G : Type) [Group G] [MulSemiringAction G L] [Finite G], (∀ (g : G) (x : L), v (g • x) = v x) → ∀ (N : Subgroup G) (i : ℝ≥0), i < 1 → (∀ τ ∈ N, ∀ x : L, v x ≤ 1 → v (τ • x - x) ≤ i) → ∀ σ : G, Moves v ⊤ σ → Moves v (Fix L N) σ := by sorry
