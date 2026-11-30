-- Prove2me | Theorems.hex_ea.hex_0d.Thm_GlobalTheory_compact_finite_leftCoset_reps
-- name    : GlobalTheory.compact_finite_leftCoset_reps
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-24T22:14:06.926944+00:00
-- url     : https://prove2.me/theorems/ea0d7cc2-d870-4747-8ba9-ffa1abae00dc
-- title:
--   Global Theory: compact finite left Coset reps
-- statement:
--   The Global Theory construction uses the compact finite left Coset reps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactCoveredByOpenCosets.lean#L9-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactCoveredByOpenCosets.lean#L9-L34

import Mathlib
import Definitions.hex_a4.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmAOneApply
import Definitions.hex_75.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactCoveredByOpenCosets
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory ValuativeRel GlobalTheory.SplitFlip GlobalTheory.SmGL GlobalTheory.WeilM GlobalTheory.RankFibre GlobalTheory.SplitWeil GlobalTheory.RankFibreKer
open GlobalTheory
open scoped Pointwise

theorem GlobalTheory.compact_finite_leftCoset_reps : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (K : Subgroup G), IsOpen (K : Set G) →
    ∀ C : Set G, IsCompact C →
    ∃ R : Finset G, (∀ r ∈ R, ∀ r' ∈ R, r⁻¹ * r' ∈ K → r = r') ∧ ∀ g ∈ C, ∃ r ∈ R, r⁻¹ * g ∈ K := by sorry
