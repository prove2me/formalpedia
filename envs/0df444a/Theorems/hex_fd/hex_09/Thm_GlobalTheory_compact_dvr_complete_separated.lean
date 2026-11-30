-- Prove2me | Theorems.hex_fd.hex_09.Thm_GlobalTheory_compact_dvr_complete_separated
-- name    : GlobalTheory.compact_dvr_complete_separated
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:24:34.410544+00:00
-- url     : https://prove2.me/theorems/fd09c06e-8d35-4b82-95f5-d4139b37a1a6
-- title:
--   Global Theory: compact dvr complete separated
-- statement:
--   The Global Theory construction uses the compact dvr complete separated property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CompactDvrAdicCompleteSeparatedUniformizer.lean#L5-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CompactDvrAdicCompleteSeparatedUniformizer.lean#L5-L34

import Mathlib
import Definitions.hex_9b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompactDvrAdicCompleteSeparatedUniformizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.compact_dvr_complete_separated : ∀ {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [TopologicalSpace O] [IsTopologicalRing O] [CompactSpace O] [T2Space O], IsAdic (IsLocalRing.maximalIdeal O) → ∀ (ϖ : O), Irreducible ϖ → (∀ x : ℕ → O, ∃ a : O, ∀ n : ℕ, ∃ b : O, a - ∑ j ∈ Finset.range n, ϖ ^ j * x j = ϖ ^ n * b) ∧ (∀ a : O, (∀ n : ℕ, ∃ b : O, a = ϖ ^ n * b) → a = 0) := by sorry
