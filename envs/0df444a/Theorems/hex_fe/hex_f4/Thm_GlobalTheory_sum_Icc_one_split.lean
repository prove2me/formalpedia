-- Prove2me | Theorems.hex_fe.hex_f4.Thm_GlobalTheory_sum_Icc_one_split
-- name    : GlobalTheory.sum_Icc_one_split
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:41:51.388956+00:00
-- url     : https://prove2.me/theorems/fef4c098-9165-5efc-a55c-1a219b473e6b
-- title:
--   Global Theory: sum Icc one split
-- statement:
--   The Global Theory construction uses the sum Icc one split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightAbelDecomposition.lean#L45-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightAbelDecomposition.lean#L45-L52

import Mathlib
import Definitions.hex_0b.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightAbelDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexOrder Matrix
open GlobalTheory

theorem GlobalTheory.sum_Icc_one_split (f : ℕ → ℝ) (j N : ℕ) (h : j ≤ N) :
    ∑ i ∈ Finset.Icc 1 N, f i =
      ∑ i ∈ Finset.Icc 1 j, f i + ∑ i ∈ Finset.Icc (j + 1) N, f i := by sorry
