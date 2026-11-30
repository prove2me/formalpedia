-- Prove2me | Theorems.hex_fb.hex_23.Thm_GlobalTheory_abel_sum_Icc_one
-- name    : GlobalTheory.abel_sum_Icc_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:13:09.83621+00:00
-- url     : https://prove2.me/theorems/fb235b5d-ab62-47dd-8365-527f241df2cc
-- title:
--   Global Theory: abel sum Icc one
-- statement:
--   The Global Theory construction uses the abel sum Icc one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightAbelDecomposition.lean#L7-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightAbelDecomposition.lean#L7-L16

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

theorem GlobalTheory.abel_sum_Icc_one (lam x : ℕ → ℝ) (n : ℕ) (hn : 1 ≤ n) :
    ∑ i ∈ Finset.Icc 1 n, lam i * x i =
      (∑ i ∈ Finset.Ico 1 n, (lam i - lam (i + 1)) * ∑ l ∈ Finset.Icc 1 i, x l) +
        lam n * ∑ l ∈ Finset.Icc 1 n, x l := by sorry
